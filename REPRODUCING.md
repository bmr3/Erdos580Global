# Reproducibility checklist

The exact source bundle, PDF, LaTeX source, and recorded audit are included in
this repository. No SAT solver, external proof certificates, or custom Lean
axioms are required.

## Fresh checkout (Linux or macOS)

Prerequisites: Git, Bash, the Lean version manager elan, internet access for
Mathlib and its binary dependency cache, and standard shell utilities.

```sh
git clone https://github.com/bmr3/Erdos580Global.git
cd Erdos580Global
elan toolchain install leanprover/lean4:v4.28.0
# Verify the archived proof sources and recorded logs BEFORE replay:
sha256sum -c SHA256SUMS
# On macOS without sha256sum, use: shasum -a 256 -c SHA256SUMS
set -o pipefail
bash reproduce.sh 2>&1 | tee replay.log
```

The checked-in `lean-toolchain` selects Lean 4.28.0. The script clones Mathlib
v4.28.0 and refuses to work with a different commit from
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
It obtains the needed Mathlib cache and builds all six local modules from their
Lean sources in a new temporary directory. Cache downloads may take time.

**Success criterion:** the last line of the script must be:

```text
PASS: 16 declarations audited; no nonstandard axioms, no proof escapes; all six modules checked from source.
```

For an existing mathlib checkout and already downloaded cache:

```sh
MATHLIB_DIR=/absolute/path/to/mathlib SKIP_CACHE=1 bash reproduce.sh
```

The recorded verification used that latter mode, with the pinned Mathlib
revision and Lean 4.28.0. The replay script rewrites the logs under `logs/`
as fresh evidence, so their byte hashes after a replay can differ from the
recorded hashes (e.g. absolute source paths). To inspect the original logs
again, consult the pinned Git commit or extract the archive under `release/`.

## Mathematical manuscript

The PDF is included. To regenerate it from the source with a LaTeX installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error Global580_Simultaneous_Hall_Repair.tex
pdflatex -interaction=nonstopmode -halt-on-error Global580_Simultaneous_Hall_Repair.tex
```

The manuscript states a conditional structural embedding theorem for arbitrary
finite orders, not a full solution of Erdős problem 580. See the README for
the precise scope and hypotheses.
