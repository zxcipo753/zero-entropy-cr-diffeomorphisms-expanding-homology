#!/usr/bin/env python3
"""Reconcile the portable gate evidence. This script does not invoke Lean."""
import hashlib
import json
import lzma
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
assert sys.argv[1:] in ([], ["--seal"])
seal = len(sys.argv) > 1
read = lambda p: Path(p).read_text(encoding="utf-8")
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def digests(path):
    records = [line.split("  ", 1) for line in read(path).splitlines()]
    result = {name: digest for digest, name in records}
    assert len(records) == len(result)
    assert all(re.fullmatch("[0-9a-f]{64}", h) for h in result.values())
    return result


def record(path, data):
    if seal:
        Path(path).write_bytes(data.encode())
    assert Path(path).read_bytes() == data.encode(), path


src = sorted(Path("Shub").glob("*.lean"))
modules = ["Shub"] + ["Shub." + p.stem for p in src]
names = [(kind, "Shub." + name) for p in src for kind, name in
         re.findall(r"^(theorem|def|abbrev)\s+(\S+)", read(p), re.M)]
roots = [name for _, name in names]
assert roots == read("roots.txt").splitlines() and len(set(roots)) == len(roots)
assert read("Inspect.lean") == "module\nimport Shub\n" + "".join(
    "#print axioms " + r + "\n" for r in roots)
for p in src + [Path("Shub.lean"), Path("Inspect.lean")]:
    assert not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|sorryAx|True|unsafe|implemented_by|extern)\b", read(p)), p
assert "Copyright (c) 2026 Qian Peng and Peiwei Wu" in read("LICENSE")
inputs = digests("logs/inputs.sha256")
for p, h in inputs.items():
    assert sha(p) == h, p
paper = digests("manuscript.sha256")
assert paper["verify.py"] == sha("verify.py")
assert "PASS (finite arithmetic checks only)" in read("logs/finite.log")
assert "240 and 182 points" in read("logs/finite.log")
assert "Shub.prediction_regular" in roots and "Shub.pole_link" in roots
assert set(paper) == {"main.tex", "README.md", "verify.py", "CITATION.cff", "main.pdf"}
stages = read("logs/stages.log")
assert "Cold project build, cached packages" in stages
env = read("logs/environment.log").splitlines()
assert "CUDA_VISIBLE_DEVICES=" in env and "Cpus_allowed_list:\t0-7" in env
assert "15" in [x.strip() for x in env]
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    assert f"{name}=1" in env
for name in ("LEAN_NUM_THREADS", "LAKE_JOBS", "RAYON_NUM_THREADS"):
    assert f"{name}=4" in env
assert "PASS  64 original, 32 retained, 4 new" in read("logs/finite.log")
assert "PASS  integral actions, asymmetric duality, surgery ranks" in read("logs/finite.log")
assert "paper_complete: false" in read("SCOPE.md")
assert "Qian Peng and Peiwei Wu" in read("README.md")
assert "Qian Peng and Peiwei Wu" in read("SCOPE.md")
assert "10.5281/zenodo.25681829" in read("README.md")
assert "10.5281/zenodo.25681829" in read("SCOPE.md")
assert "warningAsError = true" in read("lakefile.toml")
assert "autoImplicit = false" in read("lakefile.toml")
assert "relaxedAutoImplicit = false" in read("lakefile.toml")
assert not Path("Shub/Bowen.lean").exists()
retired = set("""areaData area_obstruction necessary_growth smooth_floor
atlasCover positiveDrift capChart waitChart classified double_points filled_points
filled_dynamics bridge bridge_link six_cycle retained_cycle floorRule""".split())
for file in src:
    assert not retired.intersection(re.findall(r"\w+", read(file))), file
trust = re.fullmatch(r"project constants (\d+), axioms 0, opaques 0, unsafe 0",read("logs/trust.log").strip())
assert trust and int(trust[1]) >= len(roots)
assert stages.endswith(" PASS\n") and "Shub.ndjson.xz: OK" in stages
for key in ["version", "finite", "build", "trust", "axioms", "checker", "paranoid", "nanoda"]:
    assert f" {key} PASS\n" in stages
commands = ["lake --wfail build", "lake env leanchecker --verbose",
            "lake env leanchecker-paranoid --from-export Shub.ndjson",
            "lake env nanoda_bin nanoda_config.json"]
assert all(c in stages for c in commands)
build = read("logs/build.log")
assert "Build completed successfully" in build
assert not re.search("warning:|error:", build, re.I)
assert sorted(re.findall(r"Built (Shub[.\w]*) ", build)) == sorted(modules)
assert sorted(re.findall(r"^replaying (\S+)$", read("logs/checker.log"), re.M)) == sorted(modules)
axioms = read("logs/axioms.log")
assert re.findall(r"^'([^']+)' ", axioms, re.M) == roots
assert re.findall(r"^(Shub\.\w+)", read("logs/statements.log"), re.M) == roots
allowed = sorted(["Classical.choice", "propext", "Quot.sound"])
used = sorted({a.strip() for s in re.findall(r"axioms: \[([^\]]*)\]", axioms) for a in s.split(",")})
assert used == allowed
assert len(re.findall(r"^'[^']+' (?:depends on axioms: \[.*\]|does not depend on any axioms)$",axioms,re.M)) == len(roots)
assert "Lean default kernel accepts the solution" in read("logs/paranoid.log")
nanoda = read("logs/nanoda.log")
checked = int(re.search(r"Checked (\d+) declarations with no errors", nanoda)[1])
assert checked >= len(roots)
assert sorted(re.findall(r"^axiom ([\w.]+?)(?:\.\{| )", nanoda, re.M)) == allowed
config = json.loads(read("nanoda_config.json"))
assert config["unpermitted_axiom_hard_error"] and sorted(config["permitted_axioms"]) == allowed
assert config["num_threads"] == 4
assert config["export_file_path"] == "Shub.ndjson"
header = json.loads(read("logs/header.json"))["meta"]
assert header["exporter"] == {"name":"lean4export", "version":"3.1.0"}
assert header["lean"]["version"] == "4.35.0"
assert header["lean"]["githash"] in read("logs/version.log")
rev = json.loads(read("lake-manifest.json"))["packages"][0]["rev"]
assert rev == "56a005855ea17e0b0958f73ec801ae140b0a1679"
assert rev in read("logs/environment.log")
xz = "Shub.ndjson.xz"
assert not list(Path(".").rglob("*.ndjson"))
assert sha(xz) == digests("logs/compressed.sha256")[xz]
raw = hashlib.sha256()
with lzma.open(xz) as f:
    assert f.readline() == Path("logs/header.json").read_bytes()
    f.seek(0)
    size = 0
    # Resolve the two components of each public name in lean4export 3.1.0.
    # Check declaration records with proof or definition bodies, not references.
    ns = None
    public = {}
    exported = {}
    for chunk in iter(lambda: f.read(1 << 20), b""):
        chunk += f.readline()
        for line in re.findall(rb'^\{"(?:in|def|thm)":.*$', chunk, re.M):
            if line.startswith(b'{"in":'):
                if b'"str":"Shub"' not in line and (ns is None or ns not in line):
                    continue
                node = json.loads(line)
                st = node.get("str", {})
                if st.get("pre") == 0 and st.get("str") == "Shub":
                    namespace_id = node["in"]
                    ns = f'"pre":{namespace_id},'.encode()
                elif ns and st.get("pre") == namespace_id:
                    public[node["in"]] = "Shub." + st["str"]
            elif ns:
                kind, body = next(iter(json.loads(line).items()))
                if body["name"] in public:
                    assert "type" in body and "value" in body
                    exported[public[body["name"]]] = kind
        raw.update(chunk)
        size += len(chunk)
for kind, root in names:
    assert exported.get(root) == ("thm" if kind == "theorem" else "def"), root
assert raw.hexdigest() == digests("logs/export.sha256")["Shub.ndjson"]
assert size == int(read("logs/export.bytes"))
logs = {str(p):sha(p) for p in sorted(Path("logs").iterdir()) if p.is_file()}
payload = sorted(set(inputs) | set(logs) | {"LICENSE","README.md","SCOPE.md","audit.py",xz})
report = {
    "paper": "Zero-entropy C^r diffeomorphisms with expanding integral homology at every finite order",
    "doi": "10.5281/zenodo.25681829", "paper_complete": False,
    "scope": "SCOPE.md", "manuscript_sha256": paper,
    "concept_doi": "10.5281/zenodo.25679287",
    "manuscript_version": "3.0.0",
    "authors":["Qian Peng","Peiwei Wu"],
    "project_constants":int(trust[1]), "project_axioms":0, "project_opaques":0, "project_unsafe":0,
    "algebraic_clock_quotient":"Shub.quotient8", "seam_exactness":"Shub.seamExact8",
    "betti_computation":"Shub.ranks8", "h2_block":"Shub.onTwo8",
    "h2_radius":"Shub.h2Radius8", "total_radius":"Shub.radius8",
    "iterate_radius":"Shub.powers8", "polynomial":"Shub.polynomial8",
    "lefschetz":"Shub.lefschetz8", "index_sum":"Shub.indexSum8",
    "multiplier_spectra":"Shub.hyperbolic8","label_counts":"Shub.counts8",
    "finite_nonwandering_entropy":"Shub.finiteOmegaEntropy",
    "conditional_cocycle_limit":"Shub.growth8",
    "two_register_regularity":"Shub.prediction_regular", "pole_arc":"Shub.pole_link",
    "geometric_realization_verified":False, "nonwandering_classification_verified":False,
    "cycle_verified":False,"area_bound_verified":False,
    "lean":header["lean"], "mathlib_revision":rev, "tools_sha256":digests("logs/tools.sha256"),
    "gates_passed":4, "gates_total":4,
    "gates":[{"name":label, "command":command, "status":"PASS", "log":"logs/"+log+".log"}
             for label,command,log in zip(["cold_build","leanchecker","paranoid","nanoda"],
             commands, ["build","checker","paranoid","nanoda"])],
    "export_command":"lake env leanexport Shub -- $(cat roots.txt)",
    "exporter":header["exporter"], "export_sha256":raw.hexdigest(), "export_bytes":size,
    "compressed_sha256":sha(xz), "compressed_bytes":Path(xz).stat().st_size,
    "nanoda_declarations":checked, "modules":modules, "root_count":len(roots), "exported_roots_verified":len(roots),
    "declaration_counts":{k:sum(kind == k for kind,_ in names) for k in ["theorem","def","abbrev"]},
    "axioms":used, "finite_checks":"PASS", "cold_project_build":True,
    "dependency_cache":True, "completed_utc":stages.splitlines()[-1].split()[0],
    "inputs_sha256":inputs, "logs_sha256":logs,
    "documentation_and_audit_sha256":{p:sha(p) for p in payload if p not in inputs and p not in logs and p != xz},
}
for value in report.values():
    if isinstance(value,str) and value.startswith("Shub."):
        assert value in roots
record("verification.json", json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True)+"\n")
record("SHA256SUMS", "".join(sha(p)+"  "+p+"\n" for p in sorted(payload+["verification.json"])))
print(f"PASS 4/4 | {len(modules)} modules | {len(roots)} roots | {checked} declarations | {len(payload)+1} digests")
