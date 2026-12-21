import SquareMix

/-! Count actual images, then maximise over all shared operation tables.
The arbitrary-table bound is proved even for unsuccessful words. -/
namespace SquareBijection.Full
open Function DisequalityDispersion

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
variable {n m k d : ℕ}

def count (I : Tables (Fin n)) (T : W → Term V) : ℕ :=
  (Finset.univ.image (denote I T)).card

private def encode (A : Type) :
    Tables A ≃ A × (A → A → A) × (A → A → A) × (A → A → A) where
  toFun I := (I.o,I.D,I.G,I.H)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def disp (T : W → Term V) (n : ℕ) : ℕ := by
  classical
  letI : Fintype (Tables (Fin n)) := Fintype.ofEquiv _ (encode (Fin n)).symm
  exact Finset.univ.sup (fun I : Tables (Fin n) => count I T)

theorem disp_iff (T : W → Term V) {t : ℕ} (ht : 0 < t) :
    t ≤ disp T n ↔ ∃ I : Tables (Fin n), t ≤ count I T := by
  classical
  unfold disp
  rw [Finset.le_sup_iff ht]
  simp

theorem count_le (T : W → Term V) (I : Tables (Fin n)) : count I T ≤ disp T n := by
  by_cases h : 0 < count I T
  · exact (disp_iff T h).mpr ⟨I,le_rfl⟩
  · omega

theorem disp_le (T : W → Term V) {t : ℕ} (h : ∀ I : Tables (Fin n), count I T ≤ t) :
    disp T n ≤ t := by
  by_contra! hb
  obtain ⟨I,hI⟩ := (disp_iff T (show 0 < t+1 by omega)).mp hb
  exact (Nat.not_succ_le_self t) (hI.trans (h I))

theorem projected_count (I : Tables (Fin n)) (s : Triple Expr) (k : ℕ) :
    count I (tuple k s) =
      (Finset.univ.image (block k (run I s) ∘ project I.D)).card := by
  unfold count
  rw [run_tuple, ← Finset.image_image, Finset.card_image_of_injective _ (graph_injective _)]

/-- The graph over the attainable y-values injects into the padded image. -/
theorem count_bound (I : Tables (Fin n)) (s : Triple Expr) (k : ℕ) :
    count I (tuple k s) ≤ (Finset.univ.image (run I s)).card * n^k := by
  rw [projected_count]
  let f := padded (Y := Vec k (Fin n)) (run I s) I.o
  let g := fun a : Triple (Fin n) × Vec k (Fin n) × Fin n => join a.1 a.2.1
  have h : Finset.univ.image (block k (run I s) ∘ project I.D) ⊆
      (Finset.univ.image f).image g := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    let x := project I.D u
    let a := (first x,rest x,I.o)
    exact Finset.mem_image.mpr ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  unfold f
  rw [padded_card]
  simp [Vec]

theorem tuple_upper (s : Triple Expr) (k n : ℕ) :
    disp (tuple k s) n ≤ n^(k+3) := by
  apply disp_le
  intro I
  rw [projected_count]
  simpa [Vec] using Finset.card_le_univ
    (Finset.univ.image (block k (run I s) ∘ project I.D))

theorem tuple_sound (s : Triple Expr) (k : ℕ) (hn : 2 ≤ n)
    (h : n^(k+3) ≤ disp (tuple k s) n) :
    ∃ I : Tables (Fin n), Bijective (run I s) := by
  obtain ⟨I,hI⟩ := (disp_iff _ (pow_pos (by omega : 0 < n) _)).mp h
  refine ⟨I,(padded_threshold hn k I s).mp ?_⟩
  rw [padded_card, Nat.add_comm 3 k]
  simpa [Vec] using hI.trans (count_bound I s k)

theorem tuple_complete [NeZero n] (s : Triple Expr) (k : ℕ) (I : Tables (Fin n))
    (hD : I.D = (· - ·)) (ht : Bijective (run I s)) :
    disp (tuple k s) n = n^(k+3) := by
  apply le_antisymm (tuple_upper s k n)
  apply le_trans _ (count_le _ I)
  rw [projected_count, hD]
  have h := ((block_onto (run I s) k).mpr ht.2).comp (project_onto (n := n) (k+3))
  rw [Finset.image_univ_of_surjective h]
  simp [Vec]

theorem tuple_eventual (rels : List (Word m)) (w : Word m) (k : ℕ) (h : HasFiniteQuotient rels w) :
    ∃ N, ∀ n, N ≤ n → disp (tuple k (compile rels w)) n = n^(k+3) := by
  obtain ⟨N,hN⟩ := eventually_cyclic rels w h
  refine ⟨N+2,fun n hn => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨I,hD,ht⟩ := hN n (by omega)
  exact tuple_complete _ _ I hD ht

theorem tuple_failure (rels : List (Word m)) (w : Word m) (k : ℕ) (h : ¬ HasFiniteQuotient rels w) :
    ∀ n, 2 ≤ n → disp (tuple k (compile rels w)) n < n^(k+3) := by
  intro n hn
  exact lt_of_not_ge fun he => h ((compiledTriple_iff_finiteQuotient rels w).mp
    ⟨n,hn,tuple_sound _ k hn he⟩)

/-- Both strengthenings simultaneously for one literal tuple. -/
theorem full_reduction (rels : List (Word m)) (w : Word m) (k : ℕ) :
    (∀ v j, occurs v (tuple k (compile rels w) j)) ∧
    (∀ n, disp (tuple k (compile rels w)) n ≤ n^(k+3)) ∧
    ThreeSizes (fun n => n^(k+3) ≤ disp (tuple k (compile rels w)) n)
      (HasFiniteQuotient rels w) := by
  refine ⟨every_variable k rels w,tuple_upper _ k,threeSizes_of_bounds ?_ ?_⟩
  · exact fun n hn h => (compiledTriple_iff_finiteQuotient rels w).mp
      ⟨n,hn,tuple_sound _ k hn h⟩
  · intro h
    obtain ⟨N,hN⟩ := tuple_eventual rels w k h
    exact ⟨N,fun n hn => (hN n hn).ge⟩

/-- A syntactically full positive example for the higher target. -/
theorem mixer_full (d : ℕ) (hn : 2 ≤ n) :
    (∀ v j, occurs v (mix (d := d) Term.D Term.var j)) ∧
    disp (mix (d := d) Term.D Term.var) n = n^(d+1) ∧
    n^d+1 ≤ disp (mix (d := d) Term.D Term.var) n := by
  letI : NeZero n := ⟨by omega⟩
  let I := cyclic (n := n) (fun _ a => a)
  have he : disp (mix (d := d) Term.D Term.var) n = n^(d+1) := by
    apply le_antisymm
    · apply disp_le
      intro J
      unfold count
      simpa [Ix] using Finset.card_image_le (s := Finset.univ)
        (f := denote J (mix (d := d) Term.D Term.var))
    · apply le_trans _ (count_le _ I)
      unfold count
      rw [run_mixer,show I.D = (· - ·) from rfl,Finset.card_image_of_injective _ (mix_bijective (n := n) d).1]
      simp [Ix]
  refine ⟨mix_occurs, he, ?_⟩
  rw [he,pow_succ]
  have h := Nat.mul_lt_mul_of_pos_left (show 1 < n by omega) (pow_pos (by omega : 0<n) d)
  simpa using h

#print axioms count_bound
#print axioms tuple_eventual
#print axioms tuple_failure
#print axioms full_reduction
#print axioms mixer_full
end SquareBijection.Full
