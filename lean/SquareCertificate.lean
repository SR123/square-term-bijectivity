import SquareGrowth

/-! Final statements for the revised paper. All reductions are uniform in
the input word, with the same tuple for every size and size quantifier. -/
namespace SquareBijection.Full
open Function DisequalityDispersion

section Recovery
variable {n d : ℕ} [NeZero n]

private def diff (x : Vec d (Fin n)) (js : List (Fin d)) (a : Fin n) :=
  js.foldl (fun b j => b - x j) a

private theorem diff_cancel (x y : Vec d (Fin n)) (js : List (Fin d)) (a b : Fin n)
    (h : ∀ j ∈ js, x j = y j) (he : diff x js a = diff y js b) : a = b := by
  induction js generalizing a b with
  | nil => exact he
  | cons j js ih =>
    have hp := ih (a - x j) (b - y j) (fun i hi => h i (List.mem_cons_of_mem j hi)) he
    rw [h j (by simp)] at hp
    exact sub_left_inj.mp hp

private theorem diff_missing (x y : Vec d (Fin n)) (js : List (Fin d)) (a : Fin n)
    (i : Fin d) (hd : js.Nodup) (hi : i ∈ js) (h : ∀ j, j ≠ i → x j = y j)
    (he : diff x js a = diff y js a) : x i = y i := by
  induction js generalizing a with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj,hjs⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with rfl | hi
    · have hp := diff_cancel x y js (a - x i) (a - y i)
        (fun l hl => h l (by rintro rfl; exact hj hl)) he
      exact sub_right_inj.mp hp
    · have hne : j ≠ i := by rintro rfl; exact hj hi
      change diff x js (a - x j) = diff y js (a - y j) at he
      rw [h j hne] at he
      exact ih _ hjs hi he

/-- Agreement on all but one coordinate of a modular graph forces equality. -/
theorem recover_one (x y : Vec (d+1) (Fin n)) (i : Ix (d+1))
    (h : ∀ j, j ≠ i → graph (· - ·) x j = graph (· - ·) y j) :
    graph (· - ·) x = graph (· - ·) y := by
  apply congrArg (graph (· - ·))
  cases i with
  | none => exact funext fun j => h (some j) (by simp)
  | some i =>
    have he : diff (fun j : Fin d => x j.succ) (List.finRange d) (x 0) =
        diff (fun j : Fin d => y j.succ) (List.finRange d) (y 0) := h none (by simp)
    have ha : ∀ j, j ≠ i → x j = y j :=
      fun j hj => h (some j) (by simpa)
    suffices hp : x i = y i by
      funext j
      by_cases hj : j = i
      · exact hj.symm ▸ hp
      · exact ha j hj
    revert ha
    refine Fin.cases ?_ (fun l => ?_) i
    · intro ha
      exact diff_cancel _ _ _ _ _ (fun j _ => ha j.succ j.succ_ne_zero) he
    · intro ha
      have hz := ha 0 (Ne.symm l.succ_ne_zero)
      rw [hz] at he
      exact diff_missing (fun j : Fin d => x j.succ) (fun j : Fin d => y j.succ)
        _ _ l (List.nodup_finRange d) (List.mem_finRange l)
        (fun j hj => ha j.succ (fun e => hj (Fin.succ_injective _ e))) he

theorem tuple_recovery (k : ℕ) (I : Tables (Fin n)) (hD : I.D = (· - ·))
    (s : Triple Expr) (u v : Ix (k+3) → Fin n) (i : Ix (k+3))
    (h : ∀ j, j ≠ i → denote I (tuple k s) u j = denote I (tuple k s) v j) :
    denote I (tuple k s) u = denote I (tuple k s) v := by
  rw [run_tuple,hD] at h ⊢
  exact recover_one _ _ i h
end Recovery

/-- The two strengthenings, with d exactly as quantified in Theorem 1.
For each presentation the map from words to tuples is the explicit
syntax construction in SquareOccurrence, uniform in the alphabet size. -/
theorem revised_certificate {m : ℕ} (rels : List (Word m)) (d : ℕ) (hd : 3 ≤ d) :
    Fintype.card (Ix d) = d+1 ∧
    ∃ build : Word m → Ix d → Term (Ix d), ∀ w,
      (∀ v j, occurs v (build w j)) ∧
      (∀ n, disp (build w) n ≤ n^d) ∧
      (HasFiniteQuotient rels w → ∃ N, ∀ n, N ≤ n → disp (build w) n = n^d) ∧
      (¬ HasFiniteQuotient rels w → ∀ n, 2 ≤ n → disp (build w) n < n^d) ∧
      ThreeSizes (fun n => n^d ≤ disp (build w) n) (HasFiniteQuotient rels w) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3,by omega⟩
  refine ⟨by simp [Ix],fun w => tuple k (compile rels w),fun w => ?_⟩
  obtain ⟨ho,hu,hs⟩ := full_reduction rels w k
  exact ⟨ho,hu,tuple_eventual rels w k,tuple_failure rels w k,hs⟩

#print axioms tuple_recovery
#print axioms revised_certificate
#print axioms upper_from_cut
end SquareBijection.Full
