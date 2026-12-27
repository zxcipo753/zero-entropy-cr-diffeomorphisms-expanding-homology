# Zero-entropy Cʳ diffeomorphisms with expanding integral homology at every finite order

**Qian Peng and Peiwei Wu** · [Manuscript v3.0.0](https://doi.org/10.5281/zenodo.25681829)

paper_complete: false

This Lean companion computes the integral action for the proposed eight-dimensional example, including the degree-two and total spectral radii, and proves zero cover entropy for every homeomorphism of a nonempty compact metric space with finite nonwandering set. The manuscript supplies the geometric construction and the identification of its homology and nonwandering set. [SCOPE.md](SCOPE.md) describes exactly where these inputs enter.

## Reading the proofs

| Question | Lean entry points |
| --- | --- |
| What does filling the clock circle do to the integral generators? | [Surgery8](Shub/Surgery8.lean) · `quotient8`, `split8`, `seamExact8`, `ranks8` |
| Which matrices act in complementary degrees? | [Dim8](Shub/Dim8.lean) · `blocks8`, `dual8`, `polynomial8`, `powers8`, `h2Radius8`, `lefschetz8` |
| How do the multiplier and index calculations agree? | [Index8](Shub/Index8.lean) · `hyperbolic8`, `maximum8`, `histogram8`, `indexSum8` |
| How do finite returns control entropy and growth? | [Entropy8](Shub/Entropy8.lean) · `finiteOmegaEntropy` and [Rates8](Shub/Rates8.lean) · `growth8` |
| What survives a nonlinear change of read coordinates? | [Passage8](Shub/Passage8.lean) · `normalized8`, `transport8`, `memory8` |
| Which two-register estimates and connections remain? | [V2Read](Shub/V2Read.lean), [V2Register](Shub/V2Register.lean), [SixCycle](Shub/SixCycle.lean) · `pole_link` |

The [root module](Shub.lean) imports the full development. The [statements](logs/statements.log) and [axiom reports](logs/axioms.log) follow [roots.txt](roots.txt) in order. [Trust.lean](Trust.lean) inspects constants by their defining module, including generated declarations.

## Checking this copy

The checksum command verifies the files in this copy. A source-only checkpoint has an incomplete verification.json and lacks the generated logs and compressed export linked below. Only a complete archive supports the second command. Neither command invokes Lean.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B audit.py
```

The audit checks the compressed and decompressed digests, finds each named proof or definition body in the export, and reconciles the [four stages](logs/stages.log) with [verification.json](verification.json). The [manuscript hashes](manuscript.sha256) refer to the five files in the paper directory. Only [verify.py](verify.py) is duplicated here. The [finite checks](logs/finite.log) ran separately on the remote CPU.

## Remote reproduction

The driver expects the designated Linux worker directory, cached packages at the revision pinned in [lake-manifest.json](lake-manifest.json), and the [recorded tools](logs/tools.sha256) alongside Lean 4.35.0. It moves aside a previous project build, regenerates the logs and export, and removes the uncompressed export after verifying the round trip. Use a fresh working copy for a new run and set `WORKER_HOST` to the assigned remote address.

```sh
ssh -p 2222 -o ConnectTimeout=12 root@"$WORKER_HOST" "cd /root/lean_work/PUB95_V300_Dim8_L237 && CUDA_VISIBLE_DEVICES='' taskset -c 0-7 nice -n 15 env LEAN_NUM_THREADS=4 LAKE_JOBS=4 RAYON_NUM_THREADS=4 bash gates.sh"
```

After a new run, `python3 -I -B audit.py --seal` regenerates the evidence manifest and checksums in that working copy. The verification times belong to each run.
