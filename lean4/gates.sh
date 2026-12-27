#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 LEAN_NUM_THREADS=4 LAKE_JOBS=4 RAYON_NUM_THREADS=4
test "${CUDA_VISIBLE_DEVICES-unset}" = ""
grep -Eq '^Cpus_allowed_list:[[:space:]]+0-7$' /proc/$$/status
test "$(ps -o ni= -p $$ | tr -d ' ')" = 15
test "$PWD" = /root/lean_work/PUB95_V300_Dim8_L237
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
mkdir -p logs
exec > >(tee logs/stages.log) 2>&1
run() {
  local label="$1"
  shift
  printf '%s %s ' "$(date -u +%FT%TZ)" "$label"
  printf '%q ' "$@"
  printf '\n'
  "$@" > "logs/$label.log" 2>&1 || { tail -60 "logs/$label.log"; exit 1; }
  tail -2 "logs/$label.log"
  echo "$(date -u +%FT%TZ) $label PASS"
}
{
  date -u +%FT%TZ
  uname -sm
  grep Cpus_allowed_list /proc/$$/status
  echo "CUDA_VISIBLE_DEVICES=$CUDA_VISIBLE_DEVICES"
  ps -o ni= -p $$
  env | grep -E '^(OMP_NUM_THREADS|OPENBLAS_NUM_THREADS|MKL_NUM_THREADS|LEAN_NUM_THREADS|LAKE_JOBS|RAYON_NUM_THREADS)=' | sort
  lake --version
  git -C .lake/packages/mathlib rev-parse HEAD
} >logs/environment.log
(cd "$(lean --print-prefix)/bin" && sha256sum lean lake leanchecker leanexport leanchecker-paranoid nanoda_bin) >logs/tools.sha256
run version lake env lean --version
grep 'version 4.35.0,' logs/version.log
grep ' verify.py$' manuscript.sha256 | sha256sum -c -
run finite python3 -I -B verify.py
if grep -Enw 'sorry|admit|axiom|opaque|native_decide|sorryAx|True|unsafe|implemented_by|extern' Shub.lean Shub/*.lean; then exit 1; fi
python3 - <<'PY'
import re, pathlib
roots=[]
for file in sorted(pathlib.Path('Shub').glob('*.lean')):
    roots += ['Shub.'+name for name in re.findall(r'^(?:theorem|def|abbrev)\s+(\S+)',file.read_text(),re.M)]
assert len(roots)==len(set(roots))>0
pathlib.Path('roots.txt').write_text('\n'.join(roots)+'\n')
pathlib.Path('Inspect.lean').write_text('module\nimport Shub\n'+''.join('#print axioms '+r+'\n' for r in roots))
PY
sha256sum Trust.lean Shub.lean Shub/*.lean Inspect.lean roots.txt lakefile.toml lean-toolchain lake-manifest.json nanoda_config.json gates.sh verify.py manuscript.sha256 > logs/inputs.sha256
if test -d .lake/build; then mv .lake/build "build-dev-$(date +%s)"; fi
test ! -e .lake/build
echo 'Cold project build, cached packages'
run build lake --wfail build
run trust lake env lean -j 4 Trust.lean
run axioms lake env lean -j 4 Inspect.lean
python3 - <<'PY'
from pathlib import Path
import re
log=Path('logs/axioms.log').read_text()
for root in Path('roots.txt').read_text().splitlines():
    assert "'"+root+"'" in log, root
used={a.strip() for s in re.findall(r'axioms: \[([^\]]*)\]',log) for a in s.split(',')}
assert used=={'Classical.choice','propext','Quot.sound'},used
PY
sed 's/^#print axioms/#check/' Inspect.lean | lake env lean -j 4 --stdin > logs/statements.log
run checker lake env leanchecker --verbose
for file in Shub/*.lean; do grep -Fq "replaying Shub.$(basename "$file" .lean)" logs/checker.log; done
echo "$(date -u +%FT%TZ) lake env leanexport Shub -- (roots.txt)"
lake env leanexport Shub -- $(cat roots.txt) > Shub.ndjson 2> logs/export.log
head -1 Shub.ndjson | tee logs/header.json
python3 - <<'PY'
import json
h=json.load(open('logs/header.json'))['meta']
assert h['exporter']==dict(name='lean4export',version='3.1.0')
assert h['lean']['version']=='4.35.0'
PY
sha256sum Shub.ndjson > logs/export.sha256
wc -c < Shub.ndjson > logs/export.bytes
run paranoid lake env leanchecker-paranoid --from-export Shub.ndjson
grep -Fq 'Lean default kernel accepts the solution' logs/paranoid.log
run nanoda lake env nanoda_bin nanoda_config.json
grep -Eq 'Checked [1-9][0-9]* declarations with no errors' logs/nanoda.log
sha256sum -c logs/inputs.sha256 >/dev/null
xz -T4 -3 -c Shub.ndjson > Shub.ndjson.xz
sha256sum Shub.ndjson.xz > logs/compressed.sha256
sha256sum -c logs/compressed.sha256
test "$(xz -dc Shub.ndjson.xz | sha256sum | cut -d ' ' -f1)" = "$(cut -d ' ' -f1 logs/export.sha256)"
rm Shub.ndjson
echo "$(date -u +%FT%TZ) PASS"
