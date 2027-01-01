# Theorems 1.1 and 1.2 of the isotropic paper in Lean 4

This formalisation covers seven conclusions of M. Barchiesi and C. Mantegazza, *Quasiconvexity and polyconvexity of homogeneous isotropic integrands in the plane*, preprint (2026), [Hexagon 2612.04774v2](https://hexagonmath.org/2612.04774v2). The manuscript in this repository is dated 18 December 2026 ([PDF](../Isotropic_rank-one.pdf), [TeX](../Isotropic_rank-one.tex)). The library is called `Paper1`. The definitions and the seven propositions are in [Statements.lean](Paper1/Statements.lean), which imports only Mathlib. The [final theorem](Paper1/Main.lean) is

```lean
theorem main_goal : MainGoal := ⟨classification, converse, forward⟩
```

In the `Paper1` namespace, `MainGoal` is the conjunction `Target12 ∧ TargetQCtoROC ∧ (DiskQC → TargetROCtoQC)`. The disk inequality is an explicit hypothesis only of the final implication. The manuscript proves it in Appendix A, which is not formalised.

## What the formalisation proves

Fix a real exponent $p>1$ and a continuous, finite real-valued function $F$ on real $2\times2$ matrices. For every matrix $A$, assume $F(UAV)=F(A)$ for every pair of proper rotations and $F(rA)=r^pF(A)$ for every real $r>0$. Theorem 1.2 also assumes rank-one convexity.

| Manuscript | Conclusion under the common hypotheses | Declaration | Requires `DiskQC` |
|---|---|---|---|
| 1.1 | Quasiconvexity implies rank-one convexity | [`converse`](Paper1/Converse.lean) | No |
| 1.1 | Rank-one convexity implies quasiconvexity | [`forward`](Paper1/Forward.lean) | Yes |
| 1.2(i) | For $p>2$, polyconvexity implies $F\ge0$ everywhere | [`super_nec`](Paper1/Core.lean) | No |
| 1.2(i) | For $p>2$, nonnegativity implies polyconvexity | [`super_suff`](Paper1/Super.lean) | No |
| 1.2(ii) | For $p=2$, $F$ is polyconvex | [`quadratic`](Paper1/Quadratic.lean) | No |
| 1.2(iii) | For $1<p<2$, polyconvexity implies convexity | [`sub_nec`](Paper1/Core.lean) | No |
| 1.2(iii) | For $1<p<2$, convexity implies polyconvexity | [`sub_suff`](Paper1/Core.lean) | No |

The public types retain the manuscript's hypotheses even where they are redundant. The declaration `classification : Target12` combines the five results of Theorem 1.2. Theorem 1.1 also covers functions that change sign.

### Conventions and external hypothesis

`Mat` uses zero-based `Fin 2` indices and the Frobenius norm wherever a matrix norm appears. `Plane` is the space of real pairs with the maximum norm. `RankOneConvex` requires convexity of $t\mapsto F(A+tH)$ on the whole real line for all $A,H$ with $\det H=0$. The zero direction is included and gives a constant function. `Polyconvex` requires a finite real-valued convex function $G$ on the whole space of pairs $(A,d)$ such that $G(A,\det A)=F(A)$. The representative need not be unique.

For $A=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)$, the definitions are
$$
 s=\tfrac12\sqrt{(a+d)^2+(c-b)^2},\qquad
 t=\tfrac12\sqrt{(a-d)^2+(c+b)^2},\qquad u=s+t,\quad v=s-t .
$$
The lemma `det_moduli` proves $uv=\det A$. The disk threshold uses $u$. The Lean hypothesis is

```lean
def disk (A : Mat) : ℝ :=
  if s A + t A ≤ 1 then A.det else 2 * s A - 1

def DiskQC : Prop := MorreyQC disk
```

For every matrix $A$ and every globally $C^\infty$ map $\varphi:\mathbb R^2\to\mathbb R^2$ of period one in both coordinate directions, `MorreyQC F` means
$$
 F(A)\le\int_{[0,1]^2}F(A+D\varphi(x))\,dx.
$$
The rows of the Jacobian correspond to the output components. The real Bochner integral uses Lebesgue measure restricted to the closed square, which has mass one by `volume_cell`. The boundary has measure zero. The lemmas `jac_continuous` and `cell_integrable` establish integrability for continuous integrands, so the convention for integrating nonintegrable functions plays no role. The proof of `disk_continuous` uses equality of the two branches at $u=1$. At the origin, $v/u$ is zero by convention and the factor $u^p$ vanishes.

**Comparison with the source.** Theorem 1 of Agazzi et al. uses the moduli of the two complex components, $|a_+|=s$ and $|a_-|=t$, and the operator norm $u$. Formula (1) coincides with `disk`. The domain is “Let $Q=\mathbb R^2/\mathbb Z^2$, with $|Q|=1$”, and the tests are $C^\infty_{\mathrm{per}}(Q;\mathbb R^2)$. With these moduli and the tests lifted to the plane, the theorem requires $\int_Q (L(A+D\varphi)-L(A))\,dx\ge0$. The lemma [`disk_difference_iff`](reports/Corollaries.lean) proves equivalence with `DiskQC` by expressing both sides on the cell. Identifying functions on the torus with periodic functions on the plane is a representational convention. The inequality is assumed for every base matrix. The correspondence with the source is a mathematical judgment outside the kernel. [Agazzi et al., Theorem 1, version 2, page 1](https://arxiv.org/pdf/2609.28311v2#page=1)

## Proof routes

### The converse direction and the growth consequences

[`qc_implies_roc`](Paper1/Converse.lean) uses continuity and isotropy. A right rotation reduces the direction to a matrix supported on its first column. The one-variable test in [Wave](Paper1/Wave.lean) is $\arccos(\cos(2\pi x)/(1+1/(n+1)))/(2\pi)$. The derivatives are bounded in absolute value by one and converge to $1$ and $-1$ on the two open half-periods. Fubini's theorem, dominated convergence, and continuity yield the midpoint inequality and then convexity along the line. This Lean result requires no homogeneity. The manuscript treats a more general implication using sawtooth waves and approximation of directions.

In [Core](Paper1/Core.lean), affine minorants of a convex representative are evaluated along dilations of the determinant graph. For $p>2$, the proof divides by $r^p$ and lets $r\to\infty$. For $p<2$, it divides by $r^2$ and tests both signs of the determinant. This forces the coefficient of $d$ to vanish. Approximating each height from below then shows that the representative is independent of $d$. The lemmas `super_nonneg` and `sub_poly_iff` require fewer hypotheses than the final statements.

### The quadratic case

The lemmas [`signed_rotation`](Paper1/Rotation.lean) and [`profile_rep`](Paper1/Profile.lean) give $F(A)=u^pg(v/u)$ with $g(w)=F(\operatorname{diag}(1,w))$. For $p=2$, [Quadratic](Paper1/Quadratic.lean) and `poly_of_perspective` construct the representative
$$
  G(A,d)=Xg(d/X),\qquad X=\max\{u(A)^2,|d|\}.
$$
Its value at the cone vertex is zero. The lemma [`shear_monotone`](Paper1/Shear.lean) gives monotonicity in $X$ on the cone $X\ge|d|$. Convexity of the perspective and of $u^2$ completes the proof directly, dispensing with a supremum formula over supporting lines.

### Why the proof allows profiles with corners

Perturb $F$ by adding $\varepsilon\|A\|_{\rm F}^p$ with $\varepsilon=1/(n+1)$. The lemma [`perturb_regular`](Paper1/Perturb.lean) gives strict convexity along every nonzero determinant-zero direction. The perturbed profile also satisfies $p g(w)-2wq>0$ for every interior supporting slope $q$. The proof subtracts the smooth contribution to transfer [`weakBE`](Paper1/WeakBE.lean) and then uses the strictly positive gain from the perturbation. In [Endpoint](Paper1/Endpoint.lean), reciprocal symmetry and averaging two slopes yield the supporting line of slope $p g(1)/2$ at $1$. These results remove the need for the logarithmic regularisation of Lemma 2.1.

For $|z|<1$, [`Regular.choose`](Paper1/TwoForms.lean) tests the supporting line at $z$ by evaluating it at $\pm(p-2)/p$. When needed, the proof works with $F(\operatorname{diag}(1,-1)A)$ and transfers the result by reflection. Reflection acts on the integrand as a change of variables, with no reflection symmetry assumed for $F$. One case gives a line $C+qy$ with $|(p-2)q|\le pC$. The other compares
$$
 N=a+b(u+v)+\ell uv,\quad B=m u^p((p-2)/p-v/u),\quad
 H(u)=b+\ell u+m u^{p-1}.
$$

The theorem [`comparison_under_contacts`](Paper1/Comparison.lean) is a variant of Proposition 5.1. It assumes the profile representation, strict rank-one convexity, a continuous strictly convex profile on $[-1,1]$, the endpoint supporting line, and the strict inequality for all interior supporting slopes. At the normalised contact, it requires a line of slope $b+\ell$, equality in value, the radial identity, and negativity of the line at $\kappa=(p-2)/p$. The lemma [`Regular.moved`](Paper1/TwoForms.lean) supplies these data.

The minimum value $\gamma(q)=\min_{|y|\le1}(g(y)-qy)$ has derivative equal to the negative of its unique minimiser. The intermediate value theorem applied to $\gamma(q)+\kappa q$ gives a second line, using the negative derivative at the zero corresponding to contact at $1$. The two contacts may coincide. The [local comparison](Paper1/LocalComparison.lean) treats increments of the same sign using a symmetric rank-one segment and a differentiable minorant. For increments of opposite signs, it estimates the gap from the tangent. The one-sided estimate at ratio $-1$ suffices to rule out an interior maximum of the radial minimum. This argument replaces the smooth Hessian test in the manuscript. The comparison extends through the second root $R>1$ of $H$, where $H'(R)>0$ and $B(R,v)-N(R,v)=c>0$ is constant in $v$.

### Two uses of the comparison

- **Polyconvexity for $p>2$.** With $F\ge0$, [Super](Paper1/Super.lean) uses the plane supplied by `fixed_plane_bound`, or uses $N$ up to $R$ and [`beyond_root`](Paper1/BeyondRoot.lean) past $R$. The latter case follows the variant in §5. The plane lifts to a convex function of $(A,d)$. The proof constructs contacts on the dense set $|v|<u$, takes the supremum of the minorants, and extends equality on the determinant graph by continuity. Every $(A,d)$ is the midpoint of two points on the graph, over $A\pm\operatorname{diag}(1,d-\det A)$. This ensures that the envelope is finite everywhere. [`poly_limit`](Paper1/PolyLimit.lean) removes the perturbation by taking the pointwise limsup of the representatives truncated below at zero.
- **Quasiconvexity.** From `DiskQC`, the proof derives quasiconvexity of $L_r=r^2L(A/r)$. For a fixed test, a large radius gives the inequality for the determinant. Reflection then gives [`determinant_mean`](Paper1/Blocks.lean), and hence quasiconvexity of $D_r=L_r-\det$. The small-radius limit gives quasiconvexity of $2s$. Reflection and Jensen's inequality give quasiconvexity of $u^p$.
- **Joining the two branches.** The theorem [`glue_qc`](Paper1/GlueQC.lean) treats $N$ for $u\le R$ and $B-c$ for $u>R$. For $u\le M$ and $M\ge R$, the function is
  $$
   N + H'(R)D_R + m(p-1)(p-2)\int_R^M D_r\,r^{p-3}\,dr .
  $$
  For each test, compactness and continuity give a single $M$ that suffices for every matrix involved. The coefficient and weight are nonnegative. The sign of $D_r$ can vary. For the ray $B$ alone, the inner plane uses $b=0$, $a=m\kappa R^p$, $\ell=-mR^{p-2}$, and $c=0$. The [uniform error](Paper1/RayError.lean) tends to zero with $R^p$. This construction uses only proper integrals away from zero. The admissible lines are obtained by adding a power with a nonnegative coefficient to a ray, reflected if needed, or by using the determinant when $p=2$. Finally, [`qc_dense`](Paper1/DenseQC.lean) extends the inequality from interior contacts and [`qc_limit`](Paper1/Cell.lean) removes the perturbation by uniform convergence on compact sets.

### The disk hypothesis in the quadratic case

The uniform proof of `forward` retains the `DiskQC` hypothesis **even for $p=2$**. It uses this hypothesis to obtain the determinant mean identity and quasiconvexity of $2s$ and $u^p$. For $p=2$, the manuscript instead uses polyconvexity followed by the general implication to quasiconvexity. The result `quadratic` of Theorem 1.2(ii) is independent of the Agazzi inequality. The [dependency check](reports/DependencyCheck.txt) follows both types and bodies starting from the public theorems.

## Scope

The formalisation excludes the proof of A.1, the equivalences between classes of tests, the general implication from polyconvexity to quasiconvexity, automatic regularity, Lemmas 2.1 and 2.2 (the Lean route replaces them by the strict perturbation and a local comparison for profiles with corners, and formalises neither), the general construction of the projected coefficients and the extension in §3, the supremum formula (3.10), the improper integral formulas (4.2) and (4.3) as standalone identities, the characterisation of rank-one convexity in Lemma 4.1 (Lean proves only that the coefficient bound gives quasiconvexity, under `DiskQC`, also for $p=2$), and Remarks 4.2 and 4.3. Interior contacts of the perturbed integrands suffice for the main theorems. Theorem 4.4, which gives exact supports at every matrix for the original integrand, is outside the scope. The flow in §6, the obstruction in §7, the examples, and further consequences are also outside the scope, except for those in the corollary file described below. The criterion `poly_of_supports` is available when contacts exist everywhere. The superquadratic proof uses `poly_dense`, which only requires contacts on a dense set.

The [corollary file](reports/Corollaries.lean) assembles the two equivalences of Theorem 1.2 (`theorem12`), the equivalence in Theorem 1.1 under `DiskQC` (`theorem11`), and the integral form of the disk hypothesis (`disk_difference_iff`). It also proves `positive_part`, the corollary from the introduction that gives polyconvexity of $\max(F,0)$ for $p\ge2$ independently of the Agazzi inequality. These four declarations are in the namespace `Paper1.Audit`, outside the import graph of `main_goal`.

## Reproduction

The project uses Lean and Mathlib `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run the following commands from this folder (`Isotropic/lean` in the repository).

```sh
lake exe cache get
lake build
lake env lean reports/MainProbes.lean
lake env lean reports/AllAxioms.lean
lake env lean reports/Corollaries.lean
lake env lean reports/DependencyCheck.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Paper1
```

The four Lean probes reproduce the corresponding `.txt` files in `reports/` byte for byte. The last command replays the compiled modules with the toolchain's `leanchecker`.

The build compiles 69 modules. It reports 19 warnings and no errors. The warnings concern style, context-dependent simplification and the deprecated name `if_neg`. The sources contain no `sorry` or `admit` and declare no axioms. In `lakefile.toml`, the `autoImplicit = false` setting makes an unbound name in a statement an error instead of a silently quantified variable. The `allowNonModules` setting lets the sources keep the non-module import format alongside modular dependencies, which avoids repeated compatibility warnings.

The [query output](reports/MainProbes.txt) includes

```text
main_goal : MainGoal
def Paper1.MainGoal : Prop :=
Target12 ∧ TargetQCtoROC ∧ (DiskQC → TargetROCtoQC)
'Paper1.main_goal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The axiom list records the logical dependencies. The theorem's type also identifies the role of the Agazzi inequality. The [extended check](reports/AllAxioms.txt) queries 209 public declarations written in the sources. The [dependency probe](reports/DependencyCheck.lean) also checks private and generated declarations. The [replay with leanchecker](reports/Replay.txt) checks all 69 project modules against their imports using the toolchain's own kernel. All these checks use this single kernel implementation.

Lean formalisation by GPT-6.3 Astra with GPT-6.2 Sol.
