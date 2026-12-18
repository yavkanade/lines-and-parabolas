module
public import Std
@[expose] public section
namespace TwoGraphs
variable {F : Type} [DecidableEq F] [Lean.Grind.CommRing F]
abbrev Point (F : Type) := F × F
def total {A : Type} (X : List A) (f : A → Nat) := (X.map f).sum
def grid (X : List F) (f : Point F → Nat) :=
  total X (fun a => total X (fun b => f (a,b)))
def space (X : List F) : Prop :=
  X.Nodup ∧ (∀ a, a ∈ X) ∧ 2 ≤ X.length ∧ (1 : F) ≠ 0
def fieldList (X : List F) := space X ∧ ∀ a b : F, a*b = 0 → a = 0 ∨ b = 0
def roots (X : List F) (v : F) := total X (fun x => if x*(x-v) = 0 then 1 else 0)
def optimal (X : List F) (v : F) := ∀ w, roots X w ≤ roots X v
def graph (p : Bool) (s : Point F) (x : F) :=
  s.1*x + s.2 + (if p then x*x else 0)
def through (p : Bool) (i s : Point F) : Bool := decide (i.2 = graph p s i.1)
def row (p : Bool) (i s : Point F) : Nat := if through p i s then 1 else 0
def shift (p : Bool) (u v : F) (s : Point F) : Point F :=
  if p then (s.1 + (u+v), s.2 - u*v) else (s.1 - (u+v), s.2 + u*v)
def ties (p : Bool) (i j : Point F) : Prop :=
  ∀ s : Point F,
    shift (!p) i.1 j.1 (shift p i.1 j.1 s) = s ∧
    shift p i.1 j.1 (shift (!p) i.1 j.1 s) = s ∧
    row p i s = row (!p) i (shift p i.1 j.1 s) ∧
    row p j s = row (!p) j (shift p i.1 j.1 s)
abbrev Kernel (F : Type) := Point F → Point F → Nat
def stochastic (X : List F) (m : Nat) (D : Kernel F) :=
  0 < m ∧ ∀ s, grid X (D s) = m
def output (X : List F) (p : Bool) (D : Kernel F) (i t : Point F) :=
  grid X (fun s => row p i s * D s t)
def event (X : List F) (f : Point F → Nat) (B : Point F → Bool) :=
  grid X (fun t => if B t then f t else 0)
def mix (X : List F) (p : Bool) (v : F) : Kernel F :=
  fun s t => total X (fun u => if shift p u (u+v) s = t then 1 else 0)
def within (X : List F) (p : Bool) (m : Nat) (D : Kernel F) (e : Nat) : Prop :=
  ∀ i B, event X (output X p D i) B ≤ m * event X (row (!p) i) B + e ∧
         m * event X (row (!p) i) B ≤ event X (output X p D i) B + e
def failureEvent (X : List F) (p : Bool) (m : Nat) (D : Kernel F) (e : Nat) : Prop :=
  ∃ i, event X (output X p D i) (through (!p) i) + e ≤
    m * event X (row (!p) i) (through (!p) i)
def experiment (X : List F) (p : Bool) : Prop :=
  (∀ i, grid X (row p i) = X.length) ∧
  (∀ s, grid X (fun i => row p i s) = X.length)
def averageHits (X : List F) (p : Bool) (D : Kernel F) :=
  grid X (fun i => event X (output X p D i) (through (!p) i))
def axis101 := List.finRange 101
def axis6 := List.finRange 6
def points (X : List F) := X.flatMap fun x => X.map fun y => (x,y)
def pairCount {A : Type} : List A → Nat
  | [] => 0
  | _ :: xs => xs.length + pairCount xs
variable {R : Type} [Lean.Grind.CommRing R]
def wsum {A : Type} (X : List A) (f : A → R) := (X.map f).sum
def plane (X : List F) (f : Point F → R) :=
  wsum X (fun x => wsum X (fun y => f (x,y)))
def hitWeight (X : List F) (p : Bool) (K : Point F → Point F → R) (i : Point F) :=
  plane X (fun s => plane X (fun t =>
    if through p i s && through (!p) i t then K s t else 0))
theorem existsOptimal (X : List F) (h : space X) : ∃ v, optimal X v := by sorry
theorem ringGap (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) :
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p v) ∧
    (∀ i t, through (!p) i t → output X p (mix X p v) i t = roots X v) ∧
    within X p X.length (mix X p v) ((X.length - roots X v) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (roots X v * m) ∧
      failureEvent X p m D ((X.length - roots X v) * m) := by sorry
theorem fieldGap (X : List F) (h : fieldList X) (p : Bool) :
    roots X 1 = 2 ∧ optimal X 1 ∧
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p 1) ∧
    within X p X.length (mix X p 1) ((X.length - 2) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (2*m) ∧
      failureEvent X p m D ((X.length - 2) * m) := by sorry
theorem example101 (p : Bool) :
    (points axis101).Nodup ∧ (∀ i : Point (Fin 101), i ∈ points axis101) ∧
    (points axis101).length = 10201 ∧ pairCount (points axis101) = 52025100 ∧
    experiment axis101 p ∧ experiment axis101 (!p) ∧
    (∀ i j : Point (Fin 101), ties p i j) ∧
    stochastic axis101 101 (mix axis101 p 1) ∧
    within axis101 p 101 (mix axis101 p 1) (99 * 101) ∧
    ∀ m D, stochastic axis101 m D →
      averageHits axis101 p D ≤ 10201 * (2*m) ∧
      failureEvent axis101 p m D (99 * m) := by sorry
theorem example6 (p : Bool) :
    roots axis6 1 = 4 ∧ optimal axis6 1 ∧
    experiment axis6 p ∧ experiment axis6 (!p) ∧
    (∀ i j : Point (Fin 6), ties p i j) ∧
    stochastic axis6 6 (mix axis6 p 1) ∧
    within axis6 p 6 (mix axis6 p 1) (2 * 6) ∧
    ∀ m D, stochastic axis6 m D →
      averageHits axis6 p D ≤ 36 * (4*m) ∧
      failureEvent axis6 p m D (2 * m) := by sorry
theorem arbitraryWeights [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    [Lean.Grind.OrderedRing R] (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool)
    (K : Point F → Point F → R) (nonneg : ∀ s t, 0 ≤ K s t) (unit : ∀ s, plane X (K s) = 1) :
    plane X (hitWeight X p K) ≤ plane X (fun _ => roots X v • (1 : R)) ∧
    ∃ i, hitWeight X p K i ≤ roots X v • (1 : R) := by sorry
end TwoGraphs
