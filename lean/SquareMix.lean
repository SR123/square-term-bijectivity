import SquareOccurrence

/-! Semantics of the all-occurrence compiler, and the exact inverse over Fin n. -/
namespace SquareBijection.Full
open Function

variable {A V : Type} {d k n : ℕ}

theorem val_fold (I : Tables A) (u : V → A) (x : Vec d (Term V)) (z : Term V) :
    val I u (foldD Term.D x z) = foldD I.D (fun j => val I u (x j)) (val I u z) := by
  unfold foldD
  induction List.finRange d generalizing z with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

theorem val_mix (I : Tables A) (u : Ix d → A) (j : Ix d) :
    val I u (mix Term.D Term.var j) = mix I.D u j := by
  cases j <;> simp only [mix, insertLast, val, val_fold]

def project (D : A → A → A) (u : Ix d → A) : Vec d A := fun j => mix D u (some j)

/-- Apply the original triple only to the first three inputs. -/
def block (k : ℕ) (f : Triple A → Triple A) (x : Vec (k+3) A) :=
  join (f (first x)) (rest x)

theorem val_ys (I : Tables A) (s : Triple Expr) (u : Ix (k+3) → A) :
    (fun j => val I u (ys k s j)) = block k (run I s) (project I.D u) := by
  have hp (j : Fin (k+3)) : val I u (p (k+3) j) = project I.D u j :=
    val_mix I u (some j)
  have hf (a : Expr) : val I u (plug (first (p (k+3))) a) =
      eval I (first (project I.D u)) a := by rw [val_plug]; simp only [first,hp]
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j) j
  · exact hf _
  · exact hf _
  · exact hf _
  · exact hp i.succ.succ.succ

def graph (D : A → A → A) (y : Vec (d+1) A) := insertLast y (checksum D y)

theorem graph_injective (D : A → A → A) : Injective (graph (d := d) D) := by
  intro y z h
  funext j
  exact congrFun h (some j)

theorem run_tuple (I : Tables A) (s : Triple Expr) (k : ℕ) :
    denote I (tuple k s) = graph I.D ∘ (block k (run I s) ∘ project I.D) := by
  funext u j
  simp only [comp_apply, ← val_ys, denote, tuple, graph]
  cases j with
  | some i => rfl
  | none => exact val_fold _ _ _ _

theorem run_mixer (I : Tables A) (d : ℕ) :
    denote I (mix (d := d) Term.D Term.var) = mix I.D := by
  funext u j
  exact val_mix I u j

theorem block_onto (f : Triple A → Triple A) (k : ℕ) [Nonempty A] :
    Surjective (block k f) ↔ Surjective f := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (join y (fun _ => Classical.arbitrary A : Vec k A))
    exact ⟨first x, by simpa only [block,first_join] using congrArg first hx⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (first y)
    exact ⟨join x (rest y),by simp [block,hx]⟩

section Modular
variable [NeZero n]

def unfoldD (x : Vec d (Fin n)) (q : Fin n) :=
  (List.finRange d).foldr (fun j a => a + x j) q

theorem unfold_fold (x : Vec d (Fin n)) (z : Fin n) :
    unfoldD x (foldD (· - ·) x z) = z := by
  unfold unfoldD foldD
  induction List.finRange d generalizing z with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons,List.foldl_cons,ih,sub_add_cancel]

theorem fold_unfold (x : Vec d (Fin n)) (q : Fin n) :
    foldD (· - ·) x (unfoldD x q) = q := by
  unfold unfoldD foldD
  induction List.finRange d with
  | nil => rfl
  | cons j js ih => simp only [List.foldr_cons,List.foldl_cons,add_sub_cancel_right,ih]

def unmix (u : Ix d → Fin n) : Ix d → Fin n :=
  let x := fun j => u (some j) + u none
  insertLast x (unfoldD x (u none))

theorem mix_bijective (d : ℕ) :
    Bijective (mix (d := d) (A := Fin n) (· - ·)) := by
  have h₁ : LeftInverse unmix (mix (d := d) (A := Fin n) (· - ·)) := by
    intro u
    funext j
    cases j <;> simp [mix,unmix,insertLast,unfold_fold]
  have h₂ : RightInverse unmix (mix (d := d) (A := Fin n) (· - ·)) := by
    intro u
    funext j
    cases j <;> simp [mix,unmix,insertLast,fold_unfold]
  exact ⟨h₁.injective,h₂.surjective⟩

theorem project_onto (d : ℕ) :
    Surjective (project (d := d) (A := Fin n) (· - ·)) := by
  intro y
  obtain ⟨u,hu⟩ := (mix_bijective (n := n) d).2 (insertLast y 0)
  exact ⟨u, funext fun j => congrFun hu (some j)⟩

end Modular
#print axioms run_tuple
#print axioms mix_bijective
end SquareBijection.Full
