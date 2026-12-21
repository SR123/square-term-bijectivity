import SquareDispersion

/-! Extension of tables, exact direct powers and the three quantifiers for
the upper target. Only the two numerical inequalities of (7) are assumed
for the min-cut application. -/
namespace SquareBijection.Full
open Function

variable {A B V W : Type} {n b j : ℕ}

def enlarge (I : Tables A) (i : A → B) (r : B → A) : Tables B :=
  ⟨i I.o,fun a b => i (I.D (r a) (r b)),fun a b => i (I.G (r a) (r b)),
    fun a b => i (I.H (r a) (r b))⟩

theorem val_enlarge (I : Tables A) (i : A → B) (r : B → A) (h : LeftInverse r i)
    (u : V → A) (t : Term V) :
    val (enlarge I i r) (i ∘ u) t = i (val I u t) := by
  induction t <;> simp_all only [val,enlarge,comp_apply,h _]

def powerTables (I : Tables A) (e : B ≃ (Fin j → A)) : Tables B :=
  ⟨e.symm (fun _ => I.o),fun a b => e.symm (fun l => I.D (e a l) (e b l)),
    fun a b => e.symm (fun l => I.G (e a l) (e b l)),
    fun a b => e.symm (fun l => I.H (e a l) (e b l))⟩

theorem val_power (I : Tables A) (e : B ≃ (Fin j → A)) (u : V → B) (t : Term V) (l : Fin j) :
    e (val (powerTables I e) u t) l = val I (fun v => e (u v) l) t := by
  induction t <;> simp_all [val,powerTables]

variable [Fintype V] [DecidableEq V] [Fintype W]

theorem disp_mono (T : W → Term V) : Monotone (disp T) := by
  intro a b hab
  apply disp_le T
  intro I
  let i := Fin.castLE hab
  have hi : Injective i := Fin.castLE_injective hab
  letI : Nonempty (Fin a) := ⟨I.o⟩
  let r := invFun i
  let J := enlarge I i r
  apply le_trans _ (count_le T J)
  apply Finset.card_le_card_of_injOn (fun y => i ∘ y)
  · intro y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨i ∘ u,Finset.mem_univ _,
      funext fun l => val_enlarge I i r (leftInverse_invFun hi) u (T l)⟩
  · exact fun _ _ _ _ h => funext fun l => hi (congrFun h l)

/-- Product interpretations give exactly M^j distinct outputs. -/
theorem count_power (T : W → Term V) (I : Tables (Fin n))
    (e : Fin (n^j) ≃ (Fin j → Fin n)) :
    count (powerTables I e) T = count I T ^ j := by
  classical
  let S := Finset.univ.image (denote I T)
  let g (y : Fin j → ↥S) (w : W) := e.symm (fun l => (y l).val w)
  have hg : Injective g := by
    intro x y h
    funext l
    apply Subtype.ext
    funext w
    exact congrFun (e.symm.injective (congrFun h w)) l
  have he : Finset.univ.image (denote (powerTables I e) T) = Finset.univ.image g := by
    ext y
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      let x (l : Fin j) := fun v => e (u v) l
      let z (l : Fin j) : ↥S := ⟨denote I T (x l),
        Finset.mem_image.mpr ⟨x l,Finset.mem_univ _,rfl⟩⟩
      refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
      funext w
      apply e.injective
      rw [show g z w = e.symm (fun l => (z l).val w) from rfl, e.apply_symm_apply]
      exact funext fun l => (val_power I e u (T w) l).symm
    · intro h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      have hp (l : Fin j) : ∃ u, denote I T u = (z l).val := by
        obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (z l).property
        exact ⟨u,hu⟩
      choose x hx using hp
      let u := fun v => e.symm (fun l => x l v)
      refine Finset.mem_image.mpr ⟨u,Finset.mem_univ _,?_⟩
      funext w
      apply e.injective
      unfold g
      rw [e.apply_symm_apply]
      funext l
      change e (val (powerTables I e) u (T w)) l = _
      rw [val_power]
      simpa only [u,e.apply_symm_apply] using
        (show val I (x l) (T w) = (z l).val w from congrFun (hx l) w)
  unfold count
  rw [he,Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fun]
  rw [Fintype.card_coe, Fintype.card_fin]

theorem disp_power (T : W → Term V) (j : ℕ) (h : 0 < disp T n) :
    disp T n ^ j ≤ disp T (n^j) := by
  obtain ⟨I,hI⟩ := (disp_iff T h).mp le_rfl
  let e : Fin (n^j) ≃ (Fin j → Fin n) := Fintype.equivOfCardEq (by simp)
  apply le_trans (Nat.pow_le_pow_left hI j)
  rw [← count_power T I e]
  exact count_le _ _

theorem powers_infinite (T : W → Term V) (d ε : ℕ) (hε : ε ≤ 1) :
    (∃ n, 2 ≤ n ∧ n^d + ε ≤ disp T n) ↔
      Set.Infinite {n | 2 ≤ n ∧ n^d + ε ≤ disp T n} := by
  refine ⟨?_,fun h => h.nonempty⟩
  rintro ⟨n,hn,h⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  have hg := (Nat.lt_two_pow_self (n := a+1)).trans_le (Nat.pow_le_pow_left hn (a+1))
  refine ⟨n^(a+1),⟨by omega,?_⟩,by omega⟩
  have hp := pow_pos (by omega : 0 < n) d
  apply le_trans _ (disp_power T (a+1) (n := n) (by omega))
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  rcases Nat.eq_zero_or_pos ε with h0 | h1
  · rw [h0,Nat.add_zero]
    exact Nat.pow_le_pow_left (by omega) _
  · have hh := Nat.pow_lt_pow_left (show n^d < disp T n by omega) (show a+1 ≠ 0 by omega)
    omega

end SquareBijection.Full

namespace SquareBijection

/-- Generic dispersion function. The graph-theoretic inputs are external. -/
theorem upper_sizes (delta : ℕ → ℕ) (rho d : ℕ)
    (cut : ∀ n, 2 ≤ n → delta n ≤ n^rho)
    (routing : ∃ K N : ℕ, ∀ n, N ≤ n → n^rho ≤ K * delta n) :
    ThreeSizes (fun n => n^d + 1 ≤ delta n) (d+1 ≤ rho) := by
  apply threeSizes_of_bounds
  · exact fun n hn h => (oneUnit_iff_cutExponent delta rho d cut routing).mp ⟨n,hn,h⟩
  · intro h
    obtain ⟨K,N,hr⟩ := routing
    refine ⟨N+K+2, ?_⟩
    intro n hn
    have hm := hr n (by omega)
    have hp := Nat.pow_le_pow_right (by omega : 0 < n) h
    rw [Nat.pow_succ, Nat.mul_comm] at hp
    have hl := Nat.mul_lt_mul_of_pos_right (by omega : K < n)
      (show 0 < n^d from Nat.pow_pos (by omega))
    by_contra! hb
    have hu := Nat.mul_le_mul_left K (by omega : delta n ≤ n^d)
    omega

theorem upper_tagged (delta : ℕ → ℕ) (s rho d : ℕ) (hs : 0 < s)
    (cut : ∀ n, 2 ≤ n → delta n ≤ n^rho)
    (tagged : ∀ r, 2 ≤ r → r^rho ≤ delta (s*r))
    (mono : Monotone delta) :
    ThreeSizes (fun n => n^d + 1 ≤ delta n) (d+1 ≤ rho) := by
  apply upper_sizes delta rho d cut
  refine ⟨(2*s)^rho, 2*s, ?_⟩
  intro n hn
  have hr : 2 ≤ n/s := (Nat.le_div_iff_mul_le hs).mpr hn
  have hc := Nat.lt_div_mul_add (a := n) hs
  have hx := Nat.mul_le_mul_right s hr
  have he : n ≤ 2*s*(n/s) := by
    rw [Nat.mul_assoc, Nat.mul_comm s (n/s)]
    omega
  have hl := Nat.le_trans (tagged _ hr) (mono (Nat.mul_div_le n s))
  have hpow := Nat.pow_le_pow_left he rho
  rw [Nat.mul_pow] at hpow
  exact Nat.le_trans hpow (Nat.mul_le_mul_left _ hl)

namespace Full
theorem upper_from_cut {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (T : W → Term V) (s rho d : ℕ) (hs : 0 < s)
    (cut : ∀ n, 2 ≤ n → disp T n ≤ n^rho)
    (tagged : ∀ b, 2 ≤ b → b^rho ≤ disp T (s*b)) :
    ThreeSizes (fun n => n^d + 1 ≤ disp T n) (d+1 ≤ rho) :=
  upper_tagged _ s rho d hs cut tagged (disp_mono T)

#print axioms disp_mono
#print axioms count_power
#print axioms powers_infinite
#print axioms upper_from_cut
end Full
end SquareBijection
