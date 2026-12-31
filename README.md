# Rational Distances on Nonplanar Space Curves

[中文](README.zh.md) · [Preprint](manuscript/paper.pdf) · [Proof sources](manuscript/paper.tex) · [Lean statements and scope](lean/README.md) · [Lean acceptance checks](lean/Acceptance.lean) · [Rebuild the PDF](manuscript/BUILD.md)

Which curves in Euclidean three-space contain an infinite set whose pairwise distances are rational? For a geometrically integral nonplanar real algebraic curve, the possible degrees of its complex projective closure are **exactly 5 and 9**. This is a research preprint with a written proof and partial Lean verification.

## A small calculation

In equation (1) the nonic passes through the origin and the point $(-11,10,-2)/9$ at parameters 0 and 1. Their distance is $\sqrt{121+100+4}/9=5/3$. Equation (2) works for every pair of rational parameters. A separate degree argument checks that this is genuinely a degree-nine image.

## Results and limits

* Theorems 1 and 2 give the degree spectrum, smooth rational conformal lifts of degrees 6 and 10, exclusion of extra points, and one maximal infinite rational-distance set on each qualifying curve. No parametrization or genus hypothesis is needed.
* Theorems 8 and 11 and Proposition 10 determine the real conformal types and give the marked, scaled and arithmetic classification. Up to similarity the qualifying quintics have one type. The nonics are indexed by the nonnegative rationals and infinity. Scale can affect the property.
* Corollary 12 gives a sharp total degree bound of nine for a rational-distance set that **meets an algebraic curve infinitely often**. The application to arbitrary sufficiently large sets in Section 8 is conditional on the weak Bombieri–Lang hypothesis and the covering and extension result of [Zhang and Yang](https://hexagonmath.org/2612.01740v1). There is no unconditional resolution of the unrestricted covering or density problems here.
* [Qiu's equation (47)](https://arxiv.org/pdf/2608.23529v1#page=21) gives the quintic. Zhang and Yang's proof of Proposition 4.2 supplies the evenness argument, unconditionally for sets on curves over the rationals. Earlier auxiliary cubics and spectral polynomials are identified in Section 6.4. The proposed contributions include the two-line pencil bound, its use at a special center, the nonic as a distance model and the resulting classifications. No absolute priority claim is intended.

## Verify

Run from this directory. For Lean use Linux, Bash, Python 3 and the Lean 4.33.1 toolchain on PATH. There are no external Lean packages.

```sh
bash lean/verify.sh --fresh
```

The replay includes one **expected** rejection of a weaker answer. The successful end is `Kernel replay passed.` followed by `Done.`. See [the theorem map](lean/README.md) for the exact inputs. The formal proof includes the two concrete distance and image-degree certificates and a conditional reduction for general curves. The geometric and arithmetic passage from an arbitrary curve to those inputs is proved in the paper. The entire classification has not been formalized.

For the exact symbolic cross-checks use Python 3.11 or later with [SymPy 1.14.0](checks/requirements.txt). Use normal Python execution with assertions enabled.

```sh
python -m pip install -r checks/requirements.txt
python -B checks/models.py
python -B checks/marked.py
python -B checks/inversion.py
```

These tests check the parametrizations, Qiu substitution, auxiliary factorizations, matrix calculations, all 25 marked coefficients, and an independent inversion at the point of parameter 1. The last gives the similarity invariant $4232/3$. The checks use exact arithmetic and no random input. The [manuscript instructions](manuscript/BUILD.md) specify the official style revision, its checksum and PDF checks. To verify the original file manifest on Linux run `sha256sum -c SHA256SUMS` before rebuilding anything.

## Attribution and status

A human researcher initiated and directed the project. OpenAI Codex carried out the mathematical development, searches, writing, code and internal checks, including preliminary work on the degree-nine example. This material has not been peer reviewed. [Rights, reuse and attribution](NOTICE.md) covers the MIT code, CC BY 4.0 text, and third-party exceptions.
