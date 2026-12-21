import SquareGap

/-! The actual three-term compiler on every sufficiently large alphabet.
The tags need not be disjoint from the orbit. -/
namespace SquareBijection
open Function DisequalityDispersion

/-- All three size tests on nontrivial alphabets. -/
def ThreeSizes (P : ℕ → Prop) (B : Prop) : Prop :=
  ((∃ n, 2 ≤ n ∧ P n) ↔ B) ∧
  (Set.Infinite {n | 2 ≤ n ∧ P n} ↔ B) ∧
  ((∃ N, ∀ n, N ≤ n → P n) ↔ B)

theorem threeSizes_of_bounds {P : ℕ → Prop} {B : Prop}
    (sound : ∀ n, 2 ≤ n → P n → B)
    (complete : B → ∃ N, ∀ n, N ≤ n → P n) : ThreeSizes P B := by
  have a : (∃ n, 2 ≤ n ∧ P n) → B := fun ⟨n,h,p⟩ => sound n h p
  have b : Set.Infinite {n | 2 ≤ n ∧ P n} → ∃ n, 2 ≤ n ∧ P n :=
    fun h => h.nonempty
  have c : (∃ N, ∀ n, N ≤ n → P n) → Set.Infinite {n | 2 ≤ n ∧ P n} := by
    rintro ⟨N,h⟩
    apply Set.infinite_iff_exists_gt.mpr
    intro i
    exact ⟨N+i+2,⟨by omega,h _ (by omega)⟩,by omega⟩
  exact ⟨⟨a, b ∘ c ∘ complete⟩, ⟨a ∘ b, c ∘ complete⟩, ⟨a ∘ b ∘ c, complete⟩⟩

section Orbit
variable {Q : Type} [Group Q] {n m : ℕ} [NeZero n]

/-- Row 0 produces tags. Row j>0 acts by a signed generator on the
embedded group and fixes every point off that orbit. -/
noncomputable def orbitH (i : Q → Fin n) (g : Fin m → Q) (c x : Fin n) : Fin n := by
  classical
  exact if c = 0 then ⟨(x.val+1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ else
    if h : ∃ l : Letter (Fin m), tagIndex l = c.val then
      Function.extend i (fun a => i (groupLetter g (Classical.choose h) * a)) id x
    else x

theorem orbit_tag (i : Q → Fin n) (g : Fin m → Q) (j : ℕ) (hj : j < n) :
    (tagVal 0 (orbitH i g) j).val = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tagVal, orbitH, if_pos rfl]
    change ((tagVal 0 (orbitH i g) j).val + 1) % n = _
    rw [ih (by omega), Nat.mod_eq_of_lt hj]

theorem orbit_row (i : Q → Fin n) (g : Fin m → Q) (hn : 2*m < n) (l : Letter (Fin m)) :
    letterMap (cyclic (orbitH i g)) l =
      Function.extend i (fun a => i (groupLetter g l * a)) id := by
  classical
  let c := tagVal 0 (orbitH i g) (tagIndex l)
  have hc : c.val = tagIndex l := orbit_tag i g _ (lt_of_le_of_lt (tagIndex_le l) hn)
  have hne : c ≠ 0 := by
    intro h
    rw [h, Fin.val_zero] at hc
    exact (Nat.ne_of_gt (tagIndex_pos l)) hc.symm
  have h : ∃ t : Letter (Fin m), tagIndex t = c.val := ⟨l,hc.symm⟩
  have he : Classical.choose h = l := tagIndex_inj ((Classical.choose_spec h).trans hc)
  funext x
  change orbitH i g c x = _
  rw [orbitH,if_neg hne,dif_pos h,he]

theorem orbit_word (i : Q → Fin n) (hi : Injective i) (g : Fin m → Q)
    (hn : 2*m < n) (v : Word m) (a : Q) :
    evalWord (letterMap (cyclic (orbitH i g))) v (i a) = i (groupWord g v * a) := by
  induction v with
  | nil => simp [evalWord,groupWord]
  | cons l v ih =>
    rw [evalWord,ih,orbit_row i g hn,hi.extend_apply]
    simp [groupWord,mul_assoc]

theorem orbit_fixed (i : Q → Fin n) (g : Fin m → Q) (hn : 2*m < n)
    (v : Word m) (x : Fin n) (hx : ¬ ∃ a, i a = x) :
    evalWord (letterMap (cyclic (orbitH i g))) v x = x := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    rw [evalWord,ih,orbit_row i g hn]
    simp [Function.extend,hx]

/-- The explicit size bound in Section 3. -/
theorem cyclic_at_size [Fintype Q] (rels : List (Word m)) (w : Word m)
    (g : Fin m → Q) (hr : ∀ r ∈ rels, groupWord g r = 1) (hw : groupWord g w ≠ 1)
    (hn : max (Fintype.card Q) (2*m+1) ≤ n) :
    ∃ H : Fin n → Fin n → Fin n, Bijective (run (cyclic H) (compile rels w)) := by
  obtain ⟨hQ,hm⟩ := max_le_iff.mp hn
  let j := Fin.castLE hQ ∘ Fintype.equivFin Q
  let i := Equiv.swap (j 1) 0 ∘ j
  have hi : Injective i := (Equiv.swap _ _).injective.comp
    ((Fin.castLE_injective hQ).comp (Fintype.equivFin Q).injective)
  have he : i 1 = 0 := Equiv.swap_apply_left _ _
  refine ⟨orbitH i g, cyclic_pass _ rels w ?_ ?_⟩
  · intro r h x
    by_cases hx : ∃ a, i a = x
    · obtain ⟨a,rfl⟩ := hx
      rw [orbit_word i hi g hm, all_group_laws g rels hr r h, one_mul]
    · exact orbit_fixed i g hm r x hx
  · rw [← he,orbit_word i hi g hm,mul_one]
    exact fun h => hw (hi h)
end Orbit

variable {m : ℕ}

theorem eventually_cyclic (rels : List (Word m)) (w : Word m) (h : HasFiniteQuotient rels w) :
    ∃ N, ∀ n, N ≤ n → ∃ I : Tables (Fin n), I.D = (· - ·) ∧
      Bijective (run I (compile rels w)) := by
  obtain ⟨Q,hg,hf,g,hr,hw⟩ := (finite_model_iff_quotient rels w).mpr h
  letI := hg
  letI := hf
  refine ⟨max (Fintype.card Q) (2*m+1),fun n hn => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨H,hH⟩ := cyclic_at_size rels w g hr hw hn
  exact ⟨cyclic H,rfl,hH⟩

theorem triple_sizes (rels : List (Word m)) (w : Word m) :
    ThreeSizes (fun n => ∃ I : Tables (Fin n), Bijective (run I (compile rels w)))
      (HasFiniteQuotient rels w) := by
  apply threeSizes_of_bounds
  · exact fun n hn h => (compiledTriple_iff_finiteQuotient rels w).mp ⟨n,hn,h⟩
  · intro h
    obtain ⟨N,hN⟩ := eventually_cyclic rels w h
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨I,_,hi⟩ := hN n hn
    exact ⟨I,hi⟩

theorem padded_sizes (rels : List (Word m)) (w : Word m) (k : ℕ) :
    ThreeSizes (fun n => n^(3+k) ≤ paddedDispersion n k (compile rels w))
      (HasFiniteQuotient rels w) := by
  apply threeSizes_of_bounds
  · exact fun n hn h => (exact_maximum_iff_finiteQuotient rels w k).mp ⟨n,hn,h⟩
  · intro h
    obtain ⟨N,hN⟩ := (triple_sizes rels w).2.2.mpr h
    refine ⟨N+2,fun n hn => ?_⟩
    obtain ⟨I,hi⟩ := hN n (by omega)
    exact (max_threshold_iff (pow_pos (by omega : 0 < n) _) _).mpr
      ⟨I,(padded_threshold (by omega) k I _).mpr hi⟩

#print axioms cyclic_at_size
#print axioms triple_sizes
#print axioms padded_sizes
end SquareBijection
