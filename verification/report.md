# Lean Verification Report: JSP-000984 (Erdős Problem #1179)

## Conclusion

> **Overall verdict: Verification passed.**
>
> For JSP-000984 (Erdős Problem #1179, solved mathematically by P. Erdős and R. R. Hall, *Houston Journal of Mathematics* 2 (1976), no. 2, pp. 173 to 180), this submission at proof repository commit SHA `e96c45a33892c3f2b760514284055b4aeb4fe7fd` fully solves the original problem. Decisive reason: an unmodified clean build from source of all five project modules succeeded with exit code 0 and zero warnings in an isolated checkout; the official `lean-verify` automation (`audit.py preflight` and `audit.py run`) returned `mechanical_status: standard_axioms_only` and `inputs_stable: true` with exit code 0 across both target declarations (`JSP000984.erdos_1179` and `JSP000984.erdos_1179_lower_bound`), depending exclusively on `[propext, Classical.choice, Quot.sound]`; and semantic statement review confirms complete coverage of all `0 < ε < 1` and all sequences of finite abelian groups `G_i` with `|G_i| → ∞`, without extra hypotheses.

| Required question | Explicit judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | Yes | `JSP000984.repCount`, `JSP000984.IsBalanced`, `JSP000984.successProbability`, `JSP000984.erdos_1179`, and `JSP000984.erdos_1179_lower_bound` match Erdős Problem #1179 ([ErRe65], pp. 127 to 138; [ErHa76], pp. 173 to 180) and the canonical `FormalConjectures/ErdosProblems/1179.lean` formulation. |
| Did the specified commit actually pass verification? | Yes | Clean unmodified `lake build` on commit `e96c45a33892c3f2b760514284055b4aeb4fe7fd` completed 8,929 jobs in 256 s with exit code 0 and zero warnings; `audit.py preflight` and `audit.py run` both exited 0 (`standard_axioms_only`, `inputs_stable: true`). |
| Does it fully solve the original problem? | Yes | Proves the full asymptotic theorem for every `0 < ε < 1` and every sequence of finite abelian groups `G_i` with `|G_i| → ∞` (using an explicit schedule `ehK ε N` satisfying `ehK ε N / log₂ N → 1`), together with the sharp first order lower bound `|G| ≤ 2^|A|`, with zero `sorry`, zero `admit`, and zero `native_decide`. |
| Does it meet the Lean completeness requirements for this verification? | Meets | Satisfies all criteria of `TheJustinSunPrize/awards` `skills/lean-verify/SKILL.md`: pinned toolchain `leanprover/lean4:v4.34.1`, pinned `lake-manifest.json`, zero placeholder tactics, zero nonstandard axioms, and clean isolated rebuild. |

This conclusion concerns Lean proof verification under the `lean-verify` acceptance criteria, not PR merging, awards, or payments.

## Pinned Evidence

| Field | Value |
| --- | --- |
| Verification window (UTC) | `2026-12-10T14:16:45Z` to `2026-12-10T14:25:34Z` |
| Problem identifier | `JSP-000984` (`problems/catalog-0901-1000.md#JSP-000984`, Erdős Problem #1179) |
| Problem source | `https://www.erdosproblems.com/1179` |
| Original publications | P. Erdős and A. Rényi, *Probabilistic methods in group theory*, *Journal d'Analyse Mathématique* 14 (1965), pp. 127 to 138; P. Erdős and R. R. Hall, *Probabilistic methods in group theory. II*, *Houston Journal of Mathematics* 2 (1976), no. 2, pp. 173 to 180 |
| Lean repository | `https://github.com/lluiseriksson/jsp-000984-lean` |
| Claimed branch | `main` |
| Checked proof commit (Commit A) | `e96c45a33892c3f2b760514284055b4aeb4fe7fd` |
| Report commit (Commit B) | Parent is `e96c45a33892c3f2b760514284055b4aeb4fe7fd`; adds `verification/` artifacts only without modifying any Lean source or Lake configuration |
| Target declarations | `JSP000984.erdos_1179` (`JSP000984/Main.lean`), `JSP000984.erdos_1179_lower_bound` (`JSP000984/Defs.lean`) |
| `JSP000984/Main.lean` SHA-256 | `4b38b30d1c774e1bd94eb41d23fb11d2615f49f7a11e6b0fd088c3b06f699fc6` |
| `JSP000984/Defs.lean` SHA-256 | `e6ff8bd1d7eeaca77809db3bceed92a67deac29e0a6f69920b14a2534e057c39` |
| `lean-toolchain` SHA-256 | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| `lakefile.toml` SHA-256 | `7d595f6d49e740b9ba69773d657dcaf42d61561948dcd24dd17ba7c8023aec37` |
| `lake-manifest.json` SHA-256 | `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa` |
| `targets.json` SHA-256 | `4ddfbbc5b311e6afef223abbf03de6e0ed21266d2e4a88e02f73cf5698f77d6d` |
| `audit.py` SHA-256 | `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07` |

## Mathematical Statement and Coverage

### Exact Original Problem

Let $G$ be a finite abelian group of order $N = |G|$, and for a subset $A \subseteq G$ and $g \in G$, let $F_A(g)$ be the number of subsets $S \subseteq A$ with $\sum_{x \in S} x = g$. Call $A$ $\varepsilon$-balanced if $|F_A(g) - 2^{|A|}/N| \le \varepsilon \cdot 2^{|A|}/N$ for all $g \in G$. Erdős and Rényi (1965) established that $k = \log_2 N + O(\log \log N)$ random elements suffice, and conjectured that the threshold satisfies $k(N) = (1 + o(1)) \log_2 N$ (specifically $k(N) = \log_2 N + O(\log N / \log \log N)$). Erdős and Hall (1976, *Houston J. Math.* 2, pp. 173 to 180) proved that for every $0 < \varepsilon < 1$, there exists $k(N) = (1 + o(1))\log_2 N$ such that for every sequence of finite abelian groups $G_i$ with $|G_i| \to \infty$, the probability that a uniformly random $k(|G_i|)$-element subset of $G_i$ is $\varepsilon$-balanced tends to $1$.

### Formalized Definitions and Main Theorems

In `JSP000984/Defs.lean`:

```lean
noncomputable def repCount (A : Finset G) (g : G) : ℕ :=
  (A.powerset.filter fun S ↦ ∑ x ∈ S, x = g).card

def IsBalanced (ε : ℝ) (A : Finset G) : Prop :=
  ∀ g : G, |(repCount A g : ℝ) - 2 ^ A.card / Fintype.card G| ≤
    ε * (2 ^ A.card / Fintype.card G)

noncomputable def successProbability (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) (k : ℕ) :
    ℝ :=
  (((univ : Finset G).powersetCard k).filter (IsBalanced ε)).card /
    ((univ : Finset G).powersetCard k).card

theorem erdos_1179_lower_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ A : Finset G, IsBalanced ε A → Fintype.card G ≤ 2 ^ A.card
```

In `JSP000984/Main.lean`:

```lean
theorem erdos_1179 : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k : ℕ → ℕ,
    Tendsto (fun N : ℕ ↦ (k N : ℝ) / Real.logb 2 N) atTop (nhds 1) ∧
      ∀ (G : ℕ → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)],
        Tendsto (fun i ↦ Fintype.card (G i)) atTop atTop →
          Tendsto (fun i ↦ successProbability (G i) ε (k (Fintype.card (G i)))) atTop
            (nhds 1)
```

### Coverage Matrix

| Requirement | Scope and edge cases | Target theorem(s) | Coverage | Notes |
| --- | --- | --- | --- | --- |
| Exact without-replacement uniform subset probability | Uniform over `((univ : Finset G).powersetCard k)`, bridging from with-replacement tuples via exact falling factorial `descFactorial N k / N^k >= 1 - k^2 / N` | `JSP000984.erdos_1179` | Full | Verified in `JSP000984/Defs.lean` (`one_sub_successProbability_le`, `descFactorial_div_pow_ge`) |
| Arbitrary finite abelian groups `G_i` | Uses the structure theorem `AddCommGroup.equiv_directSum_zmod_of_finite'` to build a self-dual character pairing on every finite abelian group without assuming cyclic or prime order | `JSP000984.erdos_1179` | Full | Proved in `JSP000984/Characters.lean` (`exists_selfDual_pairing`) |
| Asymptotic threshold `k(N) / log₂ N → 1` | Explicit schedule `ehK ε N = kStage (Nat.log 2 N) (ehT N) (ehS ε N) (ehR0 N)` with `ehK ε N / Real.logb 2 N → 1` | `JSP000984.erdos_1179` | Full | Proved in `JSP000984/Main.lean` (`tendsto_ehK_div_logb2`) |
| Sharp first order lower bound | Every `ε`-balanced subset `A ⊆ G` (`0 < ε < 1`) satisfies `|G| ≤ 2^|A|` | `JSP000984.erdos_1179_lower_bound` | Full | Proved in `JSP000984/Defs.lean` via `sum_repCount` |

## Environment and Execution

| Item | Observed value and evidence |
| --- | --- |
| OS, architecture, isolation | Ubuntu 24.04 LTS, `Linux ns3207729 6.8.0-151-generic #151-Ubuntu SMP PREEMPT_DYNAMIC x86_64`, executed inside isolated `systemd-run` cgroup scope (`--mem 16G --cpus 4 --timeout 1800`) on a fresh `git clone` checked out at `e96c45a33892c3f2b760514284055b4aeb4fe7fd` |
| Toolchain | `lean-toolchain`: `leanprover/lean4:v4.34.1`; Lake: `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`; Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` from trusted path `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake` |
| Dependencies | `lake-manifest.json` (SHA-256 `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa`), pinning `mathlib` `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`); only `.lake/packages` was reused while all 5 project modules of `JSP000984` were compiled cleanly from source |
| Unmodified clean build | `/srv/cache/elan/toolchains/leanprover--lean4---v4.34.1/bin/lake build` in isolated checkout: exit code `0`, `8929` jobs, elapsed `256 s` (`Defs` 21 s, `Combinatorics` 26 s, `Characters` 24 s, `Main` 163 s, `JSP000984` 8.2 s), zero warnings |
| `audit.py preflight` | Exit code `0`, `ready_for_target_checks: true`, `issues: []`, clean `git_status: ""` |
| `audit.py run` | Exit code `0`, `mechanical_status: standard_axioms_only`, `inputs_stable: true`, all 8 subcommands exited `0` |

### Target Verification Summary (`audit.py run`)

| Target ID | Declaration | `lake build +<Module>` | `lake env lean <File>` | Audit file check | Status | Observed axioms |
| --- | --- | --- | --- | --- | --- | --- |
| `erdos_1179` | `JSP000984.erdos_1179` | exit 0 (13.11 s) | exit 0 (150.18 s, 0 bytes output) | exit 0 (20.86 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |
| `erdos_1179_lower_bound` | `JSP000984.erdos_1179_lower_bound` | exit 0 (23.65 s) | exit 0 (32.53 s, 0 bytes output) | exit 0 (19.71 s) | `standard_axioms_only` | `[propext, Classical.choice, Quot.sound]` |

## Source Audit and Trust Boundary

* Full source scan across all 5 Lean files (`JSP000984.lean` and `JSP000984/*.lean`, 2,678 lines total) confirmed zero occurrences of `sorry`, `admit`, `native_decide`, `implemented_by`, or custom `axiom` declarations.
* All combinatorial, Fourier, and real analytic steps (Watson's Lemma 1, exact moment bound Lemma 2, Markov Lemma 3, variance Lemma 4, exact double counting Lemma 5, multi stage refinement induction, and without replacement probability bridge) are proved directly within Lean 4 + Mathlib without external decision procedures or native code execution.
* Before and after file hashes recorded by `audit.py run` match identically (`inputs_stable: true`), and `git status` remained empty throughout verification.
* Supporting raw audit outputs (`targets.json`, `preflight_result.json`, `check_result.json`, and `clean_build.log`) are stored alongside this report in `verification/`.

