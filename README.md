# Machine-Checked Finite-Edge SU(2) Crossing Ward Identity (v2)

**AIRR.SCIENCE Record:** [ARR-2026-3B7MWNSJS18TYAA4](https://airr.science/papers/ARR-2026-3B7MWNSJS18TYAA4/) (v2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Repository:** `https://github.com/lluiseriksson/su2-crossing-ward-identity-v2` (tag `v1.0.0`)

## Overview

This repository contains the complete self-contained manuscript (`paper.tex`, `paper.pdf`), standalone zero-Mathlib Lean 4.36.0 formalization (`lean/`), AST-audited zero-float exact Python/SymPy verification suite (`src/`, `tests/`), exact verification certificates (`data/verification_certificates.json`), and vector figures (`figures/`) for **ARR-2026-3B7MWNSJS18TYAA4 v2**:

> *Machine-Checked Finite-Edge SU(2) Crossing Ward Identity: Pauli Generator Transfer, Singlet–Triplet Closure, Iterated Ward Hierarchy, and Weak Heat-Kernel Boundary*

Related AIRR.SCIENCE records in this program:
- [ARR-2026-7C7E7PRA1Y8MNAWK](https://airr.science/papers/ARR-2026-7C7E7PRA1Y8MNAWK/) — Finite-SU(2) trace–skein closure
- [ARR-2026-2FKPJ10YES8A0TWE](https://airr.science/papers/ARR-2026-2FKPJ10YES8A0TWE/) — Haar integration by parts on finite SU(2) edge spaces
- [ARR-2026-0JTZHGRV1C8G98TM](https://airr.science/papers/ARR-2026-0JTZHGRV1C8G98TM/) — Extended gauge invariance at an SU(2) crossing
- [ARR-2026-1DNF7Z9F579X8SQA](https://airr.science/papers/ARR-2026-1DNF7Z9F579X8SQA/) — Exact two-dimensional SU(2) Yang–Mills in Lean

## Quick Verification

### 1. Standalone Zero-Mathlib Lean 4.36.0 (37 Audited Theorems)
```bash
cd lean
lean -DwarningAsError=true -o SU2CrossingWard.olean SU2CrossingWard.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```
All 37 theorems compile with zero Mathlib, zero `sorry`, zero warnings, zero `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

### 2. AST Zero-Float Exact Python/SymPy Verification (5 Suites, 6/6 Pytest)
```bash
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

### 3. Licensing
- Manuscript (`paper.tex`, `paper.pdf`, `paper.md`, `paper.txt`, `figures/`): **CC-BY-4.0**
- Code (`lean/`, `src/`, `tests/`): **MIT**
- Data and metadata (`data/`, `CITATION.cff`, `LICENSES.json`): **CC0-1.0**
