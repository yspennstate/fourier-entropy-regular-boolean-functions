# Lean dependencies

The exact toolchain is in `lean-toolchain`. The Mathlib source commit is `0df444a360eaa60ab8c11dca51a86af692955474`; `mathlib-lake-manifest.json` is the Lake manifest of that checkout and pins the revisions of its dependencies.

A separate fresh Mathlib checkout can be prepared with:

```sh
elan toolchain install leanprover/lean4:v4.33.1
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
cd mathlib4
lake exe cache get
```

Then run `check_lean.py` with the pinned binary and the absolute path of that Mathlib checkout. If cache downloads are unavailable, build the dependency libraries with Lake at the same commit. The checker rejects a different Lean version or Mathlib commit, adds the pinned binary directory to PATH for leanchecker's child process, compiles both modules in dependency order, audits named axiom reports, and replays both kernels. It does not alter global elan defaults or require a pre-existing compiled certificate.
