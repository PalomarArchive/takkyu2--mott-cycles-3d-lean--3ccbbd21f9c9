# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Build log](verification/build.log) ·
[Comparator log](verification/comparator.log) ·
[Checker timestamps](verification/checker.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on this standalone
repository on 2026-12-23 UTC (`10:37:11` to `10:56:24` UTC) on an arm64 macOS
host. A single clean build and declaration audit
([`scripts/verify.sh`](../scripts/verify.sh)) was followed immediately by a
dual-kernel export comparison ([`scripts/compare.sh`](../scripts/compare.sh)),
with each Lean worker restricted to a single thread. Subsequent editorial and
metadata synchronization in [`README.md`](../README.md),
[`docs/Proof.md`](Proof.md), this document,
[`formalization.yaml`](../formalization.yaml), and
[`CITATION.cff`](../CITATION.cff) left all 378 Lean source files
(`Lean SHA256`), [`comparator.json`](../comparator.json),
[`LICENSE`](../LICENSE), toolchain and package pins, and verification scripts
byte-for-byte unchanged; [docs/verification/sources.sha256](verification/sources.sha256)
and [docs/verification/registry.log](verification/registry.log) were regenerated
and re-verified offline via `python3 -B scripts/check.py --manifest` and the
`PalomarSubmission` (`da3848c7ad9afbcc0b500209447885d2578bd38a`) static suite.

## Observed timings and resource usage

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Independent `Challenge` build | 13.71 s | 5,242 jobs; expected `sorry` warnings only at the 13 statement slots |
| `Solution` and all 373 `Mott/` modules | 997.86 s | 6,000 jobs; 374 modules built, 0 warnings |
| Module, declaration, and interface audit | 14.00 s | All 103 model definitions and 13 targets match; 6,986 distinct names audited |
| `VERIFY_JOBS=2 ./scripts/verify.sh` (total) | 1,035.65 s | Exit status 0; peak RSS 3,974,512,640 bytes |
| `./scripts/compare.sh` (total) | 117.49 s | Exit status 0; peak RSS 3,155,427,328 bytes; accepted by `con-ron` and Lean |
| Combined local verification | 1,153.14 s | 19.22 minutes total |

The first three rows are sub-stages inside `scripts/verify.sh` timed by Python's
monotonic clock. Total wall times in rows 4–5 (`1,035.65 s` and `117.49 s`) use
the wrapper's start/end wall-clock markers, while macOS `/usr/bin/time -l`
reports `1035.64 s` and `117.47 s` real time alongside maximum resident set
sizes (RSS); peak RSS measures a single-process high-water mark rather than the
simultaneous sum across concurrent workers or a Linux cgroup limit.

The `con-ron --jobs=2 --verified` replay took approximately **32.22 seconds**
between the start and acceptance markers recorded in
[docs/verification/checker.log](verification/checker.log) (`+46.57 s` to
`+78.79 s`, measured by line receipt timestamps and a monotonic clock from
comparator launch, which may include output buffering), followed by Lean's
default kernel replay in **38.66 seconds** (`+78.79 s` to `+117.45 s`). The
total wall time of `scripts/compare.sh` includes dependency resolution,
environment export for both `Challenge` and `Solution`, and full checking by
both `con-ron` and Lean's default kernel.

## Dependency closures and axioms

Every comparison target depends exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`). The local audit
([`scripts/Interface.lean`](../scripts/Interface.lean)) traversed the full
dependency graph of all 44,377 declarations (including Mathlib and Lean core
dependencies) reachable from the 6,986 distinct local names in `Solution`:

| Target | Total transitive declarations | Project-local declarations |
| --- | ---: | ---: |
| `Mott.tag_pair` | 9,267 | 8 |
| `Mott.largest_pair` | 10,433 | 19 |
| `Mott.particle_basis` | 12,662 | 66 |
| `Mott.canonical_ensemble` | 30,084 | 225 |
| `Mott.joint_histories` | 29,676 | 197 |
| `Mott.equilibrium_response` | 35,051 | 242 |
| `Mott.mesh_observables` | 32,885 | 310 |
| `Mott.spacetime_activity` | 16,135 | 211 |
| `Mott.canonical_projection` | 18,257 | 658 |
| `Mott.charge_decay` | 36,499 | 1,140 |
| `Mott.joint_exits` | 27,675 | 197 |
| `Mott.separation3D` | 42,709 | 5,565 |
| `Mott.one_body_bound` | 42,866 | 5,589 |

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) checks the Lean toolchain and
   Mathlib revision pins, canonical Apache-2.0 license text,
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff) consistency,
   [`comparator.json`](../comparator.json) exactness, file-size and line-count
   limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial def`, `implemented_by`, etc.) across all
   Lean files outside `scripts/Interface.lean` and the thirteen intentional
   placeholders in `Challenge.lean`, and acyclicity
   and full reachability of all 374 modules in the `Solution` import graph.
   The recorded manifest
   [docs/verification/sources.sha256](verification/sources.sha256) covers all
   391 verification inputs (378 Lean files plus 13 support, metadata, workflow,
   reference-output, and script files). Documentation and log updates do not
   alter this fingerprint.
2. **Single clean build.**
   After confirming that all nine pinned dependency repositories under
   `.lake/packages` are clean and match Mathlib's upstream lockfile,
   `scripts/verify.sh` moves any preexisting `.lake/build` directory outside
   the build path and builds `Challenge` and then `Solution` from an empty
   project build directory. `Challenge` is absent from the transitive import
   closure of `Solution`.
3. **Axiom audit, independent restatement, and downstream checks.**
   In parallel (`VERIFY_JOBS=2`), `scripts/verify.sh` executes:
   * [`Axioms.lean`](../Axioms.lean) on all thirteen comparison targets;
   * a generated `Restated.lean` file that copies all 103 model definitions and
     thirteen theorem statements from `Challenge.lean` into a fresh namespace
     `Restated` and proves each by applying the corresponding proved theorem
     from `Solution.lean`;
   * [`scripts/Units.lean`](../scripts/Units.lean), verifying the expanded
     labelled-trace distinct-cycle sum formula for `Mott.P₂` and the conversion
     of `Mott.separation3D` to arbitrary positive physical on-site repulsion
     $U > 0$ (including two-sided twist differentiability of the physical free
     energy and $U$-scaling of the equilibrium stiffness); and
   * [`scripts/finite_checks.py`](../scripts/finite_checks.py), checking exact
     integer and rational formulas on the full 27-particle cube
     ($L = 3$, $N = V = 27$, $U = 1$)—including $Z(0)$, $P_2(0) = 1/28$,
     nearest-neighbor $G$, leading three-hop single-axis $\mathbb{E}[W_i^2]$
     coefficient, and the two-wire
     switch counterexample—against
     [`docs/finite-checks.out`](finite-checks.out).
   Every Lean check reported exclusively `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input and traverses every local kernel declaration. It audited all 7,000
   module entries covering 6,986 distinct local names in `Solution` (5,081
   distinct theorems—5,095 theorem entries across modules, with the 14 repeated
   entries being compiler-generated auxiliary lemmas (eight `.eq_1` and six
   `.congr_simp` entries) verified to share identical constant records—1,547
   definitions, 116 inductive types, 126 constructors, and 116 recursors) and
   all 129 non-placeholder declarations in `Challenge` (26 theorems and 103
   definitions), confirming body-for-body equality of all 103 model definitions
   and exact type agreement, statement-dependency checks, and permitted-axiom
   checks for all 13 targets via `Lake.Check.compareAt` and
   `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that the committed
   [`comparator.json`](../comparator.json) contains no `external_kernels` key,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
   invokes `lake comparator`. `con-ron` accepted all 41,852 exported
   declarations (alongside 30 in-process generated `Lean.Syntax` records
   recorded in [comparator.log](verification/comparator.log)), followed by
   acceptance from Lean's default kernel (`Your solution is okay!`). The
   temporary configuration file is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `Lean SHA256` (378 Lean files) | `01bfd69f2eec5b13ea746fa68587fcc7c9d862e0f2d0371f11a0a3fc422ebf13` |
| `Inputs SHA256` (391 verification inputs) | `1001d43a21d6fb9c1de2ec439028fd966a76ea5046fff382c4e9d41b9ffec0e6` |
| Lean source inventory | 378 files, every file starting with `module`, longest file `Challenge.lean` at 559 physical lines |
| `Challenge.lean` | 559 physical lines, 25,487 bytes; 36 pinned `Mathlib.*` submodule imports |

All nine packages pinned in [`lake-manifest.json`](../lake-manifest.json) were
verified to match their exact Git commits with no tracked modifications and no
untracked `.lean` files. The only `sorry` placeholders anywhere in the project
are the thirteen intentional target slots in `Challenge.lean`, which produce
the thirteen expected warnings echoed by both the clean build and Lake
Comparator.

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.10 or newer installed, and run all commands from the repository root.
Fetching the Mathlib cache is a one-time preparation step excluded from the
timed runs above.

```bash
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 /usr/bin/time -l ./scripts/verify.sh
/usr/bin/time -l ./scripts/compare.sh
```

On Linux, omit `/usr/bin/time -l` (or use `/usr/bin/time -v`). The offline
command `python3 -B scripts/check.py --manifest` checks all 391 Lean and
support file digests against
[docs/verification/sources.sha256](verification/sources.sha256) without
invoking Lean.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a)
at commit `da3848c7ad9afbcc0b500209447885d2578bd38a`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/submission_contract.py),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/scripts/verify_submission.py)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction, arXiv and MSC2020 classifications, 13 targets with 3 permitted
axioms and no `external_kernels`, verbatim Apache-2.0 `LICENSE` matching
`CITATION.cff` and `formalization.yaml`, 9 pinned packages, and 378 `module`
Lean files with `Challenge.lean` importing only pinned `Mathlib.*` submodules
within the 1,000-line / 100 KiB hard cap (at 559 lines and 25,487 bytes,
`Challenge.lean` is below the 32 KiB preferred byte bound but above the
300-line preferred review-surface threshold, which Palomar records as a
non-blocking advisory warning).

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `da3848c7ad9afbcc0b500209447885d2578bd38a` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```bash
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs
rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "da3848c7ad9afbcc0b500209447885d2578bd38a"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert all(imp.startswith("Mathlib.") for imp in headers[q].imports)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
print(
    f"{e['files_checked']} Lean modules. Challenge: "
    f"{sr.physical_lines(q.read_text())} lines, {q.stat().st_size} bytes, "
    f"{len(headers[q].imports)} Mathlib imports."
)
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
Linux user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/`, the temporary directory, and
`/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which prints
`WARNING: Sandbox disabled, this run is not trustworthy.` at the top of
[comparator.log](verification/comparator.log)). Local scripts should only be
executed on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/da3848c7ad9afbcc0b500209447885d2578bd38a/checker-revisions.json)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas the
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (for example on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
