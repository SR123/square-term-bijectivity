import SquareSizes
import Mathlib.Data.Fintype.Option

/-! Literal term trees in the same four-symbol signature. The last coordinate
is indexed by none. The other d = k+3 positions use some j, j : Fin d. -/
namespace SquareBijection
namespace Full
open Function DisequalityDispersion

inductive Term (V : Type) where
  | var (i : V)
  | o
  | D (a b : Term V)
  | G (a b : Term V)
  | H (a b : Term V)
  deriving DecidableEq

variable {A V W : Type} {d k m : ℕ}

def val (I : Tables A) (x : V → A) : Term V → A
  | .var i => x i
  | .o => I.o
  | .D a b => I.D (val I x a) (val I x b)
  | .G a b => I.G (val I x a) (val I x b)
  | .H a b => I.H (val I x a) (val I x b)

def occurs (v : V) : Term V → Prop
  | .var i => v = i
  | .o => False
  | .D a b | .G a b | .H a b => occurs v a ∨ occurs v b

def denote (I : Tables A) (t : W → Term V) (x : V → A) (j : W) := val I x (t j)

def plug (p : Triple (Term V)) : Expr → Term V
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2
  | .o => .o
  | .D a b => .D (plug p a) (plug p b)
  | .G a b => .G (plug p a) (plug p b)
  | .H a b => .H (plug p a) (plug p b)

theorem val_plug (I : Tables A) (x : V → A) (p : Triple (Term V)) (a : Expr) :
    val I x (plug p a) = eval I (val I x p.1, val I x p.2.1, val I x p.2.2) a := by
  induction a <;> simp_all [plug,val,eval]

/-- A test on syntax alone, independent of the existence of any model. -/
def live : Expr → Prop
  | .x | .y | .z => True
  | .o => False
  | .D a b | .G a b | .H a b => live a ∨ live b

def each {B : Type} (P : B → Prop) (s : Triple B) := P s.1 ∧ P s.2.1 ∧ P s.2.2

theorem live_subst (s : Triple Expr) (h : each live s) (a : Expr) :
    live a → live (subst s a) := by
  unfold each at h
  induction a <;> simp only [live,subst] <;> tauto

theorem live_chain (ss : List (Triple Expr)) (h : ∀ s ∈ ss, each live s) :
    each live (chain ss) := by
  induction ss with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨a,b,c⟩ := ih ht
    exact ⟨live_subst s hs _ a,live_subst s hs _ b,live_subst s hs _ c⟩

theorem live_compile (rels : List (Word m)) (w : Word m) : each live (compile rels w) := by
  apply live_chain
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  simp [each,live,column,marker,row,separator]

theorem plug_occurs (p : Triple (Term V)) (v : V) (h : each (occurs v) p) (a : Expr) :
    live a → occurs v (plug p a) := by
  unfold each at h
  induction a <;> simp only [live,plug,occurs] <;> tauto

abbrev Ix (d : ℕ) := Option (Fin d)
abbrev Vec (d : ℕ) (A : Type) := Fin d → A

def insertLast (x : Vec d A) (z : A) : Ix d → A
  | none => z
  | some j => x j

def first (x : Vec (k+3) A) : Triple A := (x 0,x (Fin.succ 0),x (Fin.succ (Fin.succ 0)))
def rest (x : Vec (k+3) A) : Vec k A := fun j => x j.succ.succ.succ

def push (a : A) (x : Vec d A) : Vec (d+1) A := Fin.cons (α := fun _ => A) a x

def join (p : Triple A) (x : Vec k A) : Vec (k+3) A :=
  push p.1 (push p.2.1 (push p.2.2 x))

@[simp] theorem first_join (p : Triple A) (x : Vec k A) : first (join p x) = p := by
  rfl

@[simp] theorem rest_join (p : Triple A) (x : Vec k A) : rest (join p x) = x := by
  funext j
  simp [rest,join,push]

@[simp] theorem join_split (x : Vec (k+3) A) : join (first x) (rest x) = x := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j) j <;>
    rfl

def foldD (D : A → A → A) (x : Vec d A) (z : A) :=
  (List.finRange d).foldl (fun a j => D a (x j)) z

def checksum (D : A → A → A) (x : Vec (d+1) A) :=
  foldD D (fun j : Fin d => x j.succ) (x 0)

def mix (D : A → A → A) (u : Ix d → A) : Ix d → A :=
  let x := fun j => u (some j)
  let q := foldD D x (u none)
  insertLast (fun j => D (x j) q) q

def p (d : ℕ) : Vec d (Term (Ix d)) := fun j => mix Term.D Term.var (some j)

def ys (k : ℕ) (s : Triple Expr) : Vec (k+3) (Term (Ix (k+3))) :=
  let f := plug (first (p (k+3)))
  join (f s.1,f s.2.1,f s.2.2) (rest (p (k+3)))

/-- The paper's V_w. No tables or alphabet sizes are used to form these trees. -/
def tuple (k : ℕ) (s : Triple Expr) : Ix (k+3) → Term (Ix (k+3)) :=
  insertLast (ys k s) (checksum Term.D (ys k s))

theorem fold_occurs (v : V) (x : Vec d (Term V)) (js : List (Fin d)) (z : Term V)
    (h : occurs v z ∨ ∃ j ∈ js, occurs v (x j)) :
    occurs v (js.foldl (fun a j => Term.D a (x j)) z) := by
  induction js generalizing z with
  | nil => simpa using h
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at h
    rcases h with hz | ⟨i,hi,hx⟩
    · exact Or.inl (Or.inl hz)
    · rcases hi with rfl | hi
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨i,hi,hx⟩

theorem mix_occurs (v j : Ix d) : occurs v (mix Term.D Term.var j) := by
  have h : occurs v (foldD Term.D (fun i => Term.var (some i)) (Term.var none)) := by
    apply fold_occurs
    cases v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i,List.mem_finRange i,rfl⟩
  cases j with
  | none => exact h
  | some i => exact Or.inr h

theorem ys_occurs (s : Triple Expr) (hs : each live s) (v : Ix (k+3)) (j : Fin (k+3)) :
    occurs v (ys k s j) := by
  have h (i : Fin (k+3)) : occurs v (p (k+3) i) := mix_occurs v (some i)
  have hp : each (occurs v) (first (p (k+3))) := ⟨h _, h _, h _⟩
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j) j
  · exact plug_occurs _ _ hp _ hs.1
  · exact plug_occurs _ _ hp _ hs.2.1
  · exact plug_occurs _ _ hp _ hs.2.2
  · exact h i.succ.succ.succ

theorem every_variable (k : ℕ) (rels : List (Word m)) (w : Word m) :
    ∀ v j, occurs v (tuple k (compile rels w) j) := by
  intro v j
  have h := ys_occurs (compile rels w) (live_compile rels w) v
  cases j with
  | some i => exact h i
  | none =>
    unfold tuple insertLast checksum foldD
    apply fold_occurs
    exact Or.inl (h 0)

#print axioms every_variable
end Full
end SquareBijection
