# JSP-000984 (Erdos Problem #1179) in Lean 4

An original, independent Lean 4 (`v4.34.1`) and Mathlib formalization of **Erdos Problem #1179** (Justin Sun Prize catalog entry `JSP-000984`), proving the asymptotic theorem of Paul Erdos and Richard R. Hall on probabilistic representation of elements of finite abelian groups by subset sums.

## Mathematical Statement

Let `G` be a finite abelian group of order `N = |G|`, and for a subset `A ⊆ G` and `g ∈ G`, let `F_A(g)` be the number of subsets `S ⊆ A` whose elements sum to `g`. A subset `A` is called `ε`-balanced if for every `g ∈ G`,

`|F_A(g) - 2^|A| / N| ≤ ε * 2^|A| / N`.

For every `0 < ε < 1`, there exists a function `k : ℕ → ℕ` satisfying `k(N) / log₂ N → 1` as `N → ∞` such that along every sequence of finite abelian groups `G_i` with `|G_i| → ∞`, the probability that a uniformly random `k(|G_i|)`-element subset of `G_i` is `ε`-balanced converges to `1`.

Additionally, every `ε`-balanced subset `A ⊆ G` with `0 < ε < 1` must satisfy `|G| ≤ 2^|A|` (so `k(N) ≥ log₂ N` is best possible at first order).

## Published Mathematical Proof

* **Primary proof:** P. Erdos and R. R. Hall, *Probabilistic methods in group theory. II*, Houston Journal of Mathematics **2** (1976), no. 2, pp. 173 to 180.
* **Background:** P. Erdos and A. Renyi, *Probabilistic methods in group theory*, Journal d'Analyse Mathematique **14** (1965), pp. 127 to 138.
* **Catalog entry:** [Erdos Problem #1179](https://www.erdosproblems.com/1179) / The Justin Sun Prize `JSP-000984`.

## Formalization Structure

* [`JSP000984/Defs.lean`](JSP000984/Defs.lean): Canonical statement definitions (`repCount`, `IsBalanced`, `successProbability`), complete proof of the lower bound `JSP000984.erdos_1179_lower_bound`, with-replacement tuple representations (`tupleRep`, `IsBalancedTuple`), subset-sum convolution identities, and the exact without-replacement probability bridge (`one_sub_successProbability_le`, `descFactorial_div_pow_ge`).
* [`JSP000984/Combinatorics.lean`](JSP000984/Combinatorics.lean): Elementary integer form of Watson's Lemma 1 (`watson_lemma`), exact double-counting proof of Erdos and Hall Lemma 5 (`lemma5_exact`), and Erdos and Renyi variance identity Lemma 4 (`lemma4_variance`).
* [`JSP000984/Characters.lean`](JSP000984/Characters.lean): Self-dual character pairing on arbitrary finite abelian groups via the structure theorem (`exists_selfDual_pairing`), exact integer moment bound Lemma 2 (`lemma2_moment`), and Markov inequality Lemma 3 (`lemma3_markov`).
* [`JSP000984/Main.lean`](JSP000984/Main.lean): Inductive multi-stage refinement machine (`erdos_hall_stages`), explicit schedule `ehK ε N` with asymptotic convergence `k(N) / log₂ N → 1` (`tendsto_ehK_div_logb2`), decay of Lemma 3 and stage error terms (`tendsto_lemma3_error`, `tendsto_stage_error`), and the main theorem `JSP000984.erdos_1179`.
* [`JSP000984.lean`](JSP000984.lean): Root library import file.
* [`verification/report.md`](verification/report.md): Independent `lean-verify` audit report, clean build log, and axiom audit output.

## Building and Verifying

```bash
lake exe cache get
lake build
```

Both main targets (`JSP000984.erdos_1179` and `JSP000984.erdos_1179_lower_bound`) compile with zero errors, zero warnings, zero `sorry`, zero `admit`, and zero `native_decide`, depending strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## License

MIT License. See [`LICENSE`](LICENSE).

