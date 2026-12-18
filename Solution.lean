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
section Sums
omit [DecidableEq F] [Lean.Grind.CommRing F]
variable {A B : Type}
theorem constSum (X : List A) (n : Nat) : total X (fun _ => n) = X.length*n := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega
theorem splitSum (X : List A) (f g : A → Nat) :
    total X (fun x => f x + g x) = total X f + total X g := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega
theorem factor (X : List A) (n : Nat) (f : A → Nat) :
    total X (fun x => n * f x) = n * total X f := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]
theorem swap (X : List A) (Y : List B) (f : A → B → Nat) :
    total X (fun x => total Y (f x)) = total Y (fun y => total X (fun x => f x y)) := by
  induction X with
  | nil => simp [show ∀ g : A → Nat, total [] g = 0 from fun _ => rfl, constSum]
  | cons x X ih =>
    change total Y (f x) + total X (fun a => total Y (f a)) =
      total Y (fun b => f x b + total X (fun a => f a b))
    rw [ih, splitSum]
theorem sumMono (X : List A) (f g : A → Nat) (h : ∀ x, f x ≤ g x) :
    total X f ≤ total X g := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons x X ih => exact Nat.add_le_add (h x) ih
theorem singleton [DecidableEq A] (X : List A) (hn : X.Nodup) (a : A) (ha : a ∈ X) :
    total X (fun x => if x = a then 1 else 0) = 1 := by
  have e : total X (fun x => if x = a then 1 else 0) = X.count a := by
    clear hn ha
    induction X with
    | nil => rfl
    | cons x X ih =>
      simp only [total,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at *
      omega
  rw [e,hn.count,ite_eq_left ha]
theorem sumFilter (X : List A) (f : A → Bool) :
    total X (fun x => if f x then 1 else 0) = (X.filter f).length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    cases e : f x <;> simp [total,e] at * <;> omega
theorem gridAdd (X : List F) (f g : Point F → Nat) :
    grid X (fun i => f i + g i) = grid X f + grid X g := by
  simp only [grid,splitSum]
theorem gridFactor (X : List F) (n : Nat) (f : Point F → Nat) :
    grid X (fun i => n * f i) = n * grid X f := by
  simp only [grid,factor]
theorem gridConst (X : List F) (n : Nat) :
    grid X (fun _ => n) = X.length * X.length * n := by
  simp only [grid,constSum,Nat.mul_assoc]
theorem gridMono (X : List F) (f g : Point F → Nat) (h : ∀ i, f i ≤ g i) :
    grid X f ≤ grid X g :=
  sumMono _ _ _ (fun x => sumMono _ _ _ (fun y => h (x,y)))
theorem gridSwap (X : List F) (Y : List B) (f : Point F → B → Nat) :
    grid X (fun i => total Y (f i)) = total Y (fun b => grid X (fun i => f i b)) := by
  unfold grid
  rw [swap Y X]
  exact congrArg (total X) (funext fun x => swap X Y (fun y b => f (x,y) b))
theorem exchange (X : List F) (f : Point F → Point F → Nat) :
    grid X (fun i => grid X (f i)) = grid X (fun j => grid X (fun i => f i j)) := by
  change grid X (fun i => total X (fun x => total X (fun y => f i (x,y)))) =
    total X (fun x => total X (fun y => grid X (fun i => f i (x,y))))
  rw [gridSwap]
  exact congrArg (total X) (funext fun x => gridSwap X X (fun i y => f i (x,y)))
end Sums
theorem dot (X : List F) (h : space X) (t : Point F) :
    grid X (fun s => if s = t then 1 else 0) = 1 := by
  have a (x : F) : total X (fun y => if (x,y) = t then 1 else 0) =
      if x = t.1 then 1 else 0 := by
    obtain ⟨u,v⟩ := t
    by_cases e : x = u
    · subst x
      simpa using singleton X h.1 v (h.2.1 v)
    · simp [e, constSum]
  simp only [grid,a]
  exact singleton X h.1 _ (h.2.1 _)
theorem normalized (X : List F) (h : space X) (p : Bool) : experiment X p := by
  constructor
  · intro i
    have inner (a : F) : total X (fun b => row p i (a,b)) = 1 := by
      let v := i.2 - a*i.1 - (if p then i.1*i.1 else 0)
      have eq (b : F) : row p i (a,b) = if b = v then 1 else 0 := by
        have cross : i.2 = a*i.1 + b + (if p then i.1*i.1 else 0) ↔ b = v := by
          unfold v
          grind
        simp [row, through, graph, cross]
      simp only [eq]
      exact singleton X h.1 _ (h.2.1 _)
    simp only [grid, inner, constSum, Nat.mul_one]
  · intro s
    have inner (x : F) : total X (fun y => row p (x,y) s) = 1 := by
      simp only [row,through,decide_eq_true_eq]
      exact singleton X h.1 _ (h.2.1 _)
    simp only [grid,inner,constSum,Nat.mul_one]
omit [DecidableEq F] in
theorem undo (p : Bool) (u v : F) (s : Point F) :
    shift (!p) u v (shift p u v s) = s := by
  cases p <;> simp [shift,Prod.ext_iff] <;> grind
theorem matchAt (p : Bool) (i s : Point F) (u v : F)
    (hit : i.1 = u ∨ i.1 = v) :
    row p i s = row (!p) i (shift p u v s) := by
  have e : graph (!p) (shift p u v s) i.1 = graph p s i.1 := by
    cases p <;> simp [shift,graph] <;> grind
  simp [row,through,e]
theorem pairTies (p : Bool) (i j : Point F) : ties p i j := by
  intro s
  exact ⟨undo p _ _ _, by simpa only [Bool.not_not] using undo (!p) i.1 j.1 s,
    matchAt p i s _ _ (.inl rfl), matchAt p j s _ _ (.inr rfl)⟩
theorem reflectSum (X : List F) (h : space X) (a : F) (f : F → Nat) :
    total X (fun u => f (a-u)) = total X f := by
  have pick (b : F) : total X (fun y => if y = b then f y else 0) = f b := by
    have e (y : F) : (if y = b then f y else 0) = f b * (if y = b then 1 else 0) := by
      by_cases eq : y = b <;> simp [eq]
    simp only [e,factor,singleton X h.1 b (h.2.1 b),Nat.mul_one]
  have back (y : F) : total X (fun u => if y = a-u then f y else 0) = f y := by
    have e (u : F) : (if y = a-u then f y else 0) = f y * (if u = a-y then 1 else 0) := by
      have iff : y = a-u ↔ u = a-y := by grind
      simp only [iff]
      by_cases eq : u = a-y <;> simp [eq]
    simp only [e,factor,singleton X h.1 _ (h.2.1 _),Nat.mul_one]
  calc
    _ = total X (fun u => total X (fun y => if y = a-u then f y else 0)) :=
      congrArg (total X) (funext fun u => (pick (a-u)).symm)
    _ = _ := by rw [swap]; simp only [back]
theorem rootCount (X : List F) (h : space X) (v : F) (hv : optimal X v) (s t : Point F) :
    total X (fun x => if graph false s x = graph true t x then 1 else 0) ≤ roots X v := by
  by_cases meet : ∃ a, graph false s a = graph true t a
  · obtain ⟨a,ha⟩ := meet
    let w := (a+a) - (s.1-t.1)
    have eq (u : F) : graph false s (a-u) = graph true t (a-u) ↔ u*(u-w) = 0 := by
      simp [graph] at ha ⊢
      unfold w
      grind
    rw [← reflectSum X h a]
    simp only [eq]
    exact hv w
  · have none (x : F) : graph false s x ≠ graph true t x := fun e => meet ⟨x,e⟩
    simp [none,constSum]
theorem fits (X : List F) (v : F) : roots X v ≤ X.length := by
  have e := sumMono X (fun x => if x*(x-v) = 0 then 1 else 0) (fun _ => 1)
    (by intro x; split <;> omega)
  rw [constSum, Nat.mul_one] at e
  exact e
theorem intersection (X : List F) (h : space X) (v : F) (hv : optimal X v) (s t : Point F) :
    grid X (fun i => row false i s * row true i t) ≤ roots X v := by
  have inner (x : F) :
      total X (fun y => row false (x,y) s * row true (x,y) t) =
        if graph false s x = graph true t x then 1 else 0 := by
    by_cases e : graph false s x = graph true t x
    · rw [ite_eq_left e]
      have hit (y : F) : row false (x,y) s * row true (x,y) t =
          if y = graph true t x then 1 else 0 := by
        by_cases hy : y = graph true t x <;> simp [row,through,e,hy]
      simp only [hit]
      exact singleton X h.1 (graph true t x) (h.2.1 _)
    · have none (y : F) : row false (x,y) s * row true (x,y) t = 0 := by
        simp [row, through]
        grind
      simp [none, e, constSum]
  simp only [grid,inner]
  exact rootCount X h v hv s t
theorem overlapBound (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (s t : Point F) :
    grid X (fun i => row p i s * row (!p) i t) ≤ roots X v := by
  cases p
  · exact intersection X h v hv s t
  · simpa only [Bool.not_true,Nat.mul_comm] using intersection X h v hv t s
theorem rearrange (X : List F) (p : Bool) (D : Kernel F) :
    averageHits X p D = grid X (fun s => grid X (fun t =>
      D s t * grid X (fun i => row p i s * row (!p) i t))) := by
  have perTerm (i t : Point F) :
      (if through (!p) i t then output X p D i t else 0) =
      grid X (fun s => D s t * (row p i s * row (!p) i t)) := by
    have unit (s : Point F) : row (!p) i t * (row p i s * D s t) =
        D s t * (row p i s * row (!p) i t) := by grind
    simp only [← unit, gridFactor]
    change (if through (!p) i t then output X p D i t else 0) =
      row (!p) i t * output X p D i t
    cases e : through (!p) i t <;> simp [row, e]
  unfold averageHits event
  simp only [perTerm]
  rw [exchange]
  simp only [← gridFactor]
  rw [exchange X (fun s t => grid X (fun i => D s t * (row p i s * row (!p) i t)))]
  exact congrArg (grid X) (funext fun t =>
    exchange X (fun i s => D s t * (row p i s * row (!p) i t)))
theorem aggregate (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) :
    averageHits X p D ≤ X.length * X.length * (roots X v * m) := by
  rw [rearrange, ← gridConst]
  apply gridMono
  intro s
  have per (t : Point F) :
      D s t * grid X (fun i => row p i s * row (!p) i t) ≤ roots X v * D s t := by
    rw [Nat.mul_comm (roots X v)]
    exact Nat.mul_le_mul_left _ (overlapBound X h v hv p s t)
  have e := gridMono X _ _ per
  rw [gridFactor, hd.2 s] at e
  exact e
omit [DecidableEq F] in
theorem oneSmall (X : List F) (h : space X) (f : Point F → Nat) (n : Nat)
    (low : grid X f ≤ X.length * X.length * n) : ∃ i, f i ≤ n := by
  apply Classical.byContradiction
  intro nope
  have point (i : Point F) : n+1 ≤ f i := by
    have neg : ¬ f i ≤ n := fun hi => nope ⟨i,hi⟩
    omega
  have e := gridMono X _ _ point
  rw [gridConst,Nat.mul_add,Nat.mul_one] at e
  have hp : 0 < X.length := Nat.lt_of_lt_of_le (by decide) h.2.2.1
  have := Nat.mul_pos hp hp
  omega
theorem targetMass (X : List F) (h : space X) (p : Bool) (i : Point F) :
    event X (row p i) (through p i) = X.length := by
  have point (t : Point F) : (if through p i t then row p i t else 0) = row p i t := by
    simp [row]
  simp only [event,point]
  exact (normalized X h p).1 i
theorem lower (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) :
    failureEvent X p m D ((X.length - roots X v) * m) := by
  obtain ⟨i,hi⟩ := oneSmall X h (fun i => event X (output X p D i) (through (!p) i))
    (roots X v * m) (aggregate X h v hv p m D hd)
  refine ⟨i, ?_⟩
  rw [targetMass X h, Nat.mul_comm m X.length]
  have e : roots X v * m + (X.length-roots X v)*m = X.length*m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (fits X v)]
  exact Nat.le_trans (Nat.add_le_add_right hi _) (Nat.le_of_eq e)
theorem mixer (X : List F) (h : space X) (v : F) (p : Bool) :
    stochastic X X.length (mix X p v) := by
  refine ⟨Nat.lt_of_lt_of_le (by decide) h.2.2.1, ?_⟩
  intro s
  unfold mix
  rw [gridSwap]
  have one (u : F) : grid X (fun t => if shift p u (u+v) s = t then 1 else 0) = 1 := by
    simp only [eq_comm (a := shift p u (u+v) s)]
    exact dot X h _
  simp only [one, constSum, Nat.mul_one]
theorem preimage (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) (u : F) :
    grid X (fun s => row p i s * (if shift p u (u+v) s = t then 1 else 0)) =
    row p i (shift (!p) u (u+v) t) := by
  let other := shift (!p) u (u+v) t
  have inv : shift p u (u+v) other = t := by
    simpa only [Bool.not_not] using undo (!p) u (u+v) t
  have eq (s : Point F) : row p i s * (if shift p u (u+v) s = t then 1 else 0) =
      row p i other * (if s = other then 1 else 0) := by
    by_cases hs : s = other
    · simp [hs, inv]
    · have ne : shift p u (u+v) s ≠ t := by
        intro e
        apply hs
        exact (undo p u (u+v) s).symm.trans (congrArg (shift (!p) u (u+v)) e)
      simp [hs,ne]
  simp only [eq, gridFactor, dot X h, Nat.mul_one]
  rfl
theorem mixedOutput (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) :
    output X p (mix X p v) i t =
    total X (fun u => row p i (shift (!p) u (u+v) t)) := by
  unfold output mix
  simp only [← factor]
  rw [gridSwap]
  simp only [preimage X h v]
theorem retainedExact (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F)
    (ht : through (!p) i t) :
    output X p (mix X p v) i t = roots X v := by
  have pt := of_decide_eq_true ht
  have per (u : F) : row p i (shift (!p) u (u+v) t) =
      if (i.1-u)*((i.1-u)-v) = 0 then 1 else 0 := by
    have e : i.2 = graph p (shift (!p) u (u+v) t) i.1 ↔ (i.1-u)*((i.1-u)-v) = 0 := by
      cases p <;> simp [graph,shift] at pt ⊢ <;> grind
    simp only [row,through,decide_eq_true_eq,e]
  rw [mixedOutput X h]
  simp only [per]
  exact reflectSum X h i.1 (fun x => if x*(x-v) = 0 then 1 else 0)
theorem retained (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) :
    roots X v * row (!p) i t ≤ output X p (mix X p v) i t := by
  cases ht : through (!p) i t
  · simp [row,ht]
  · simp [row,ht,retainedExact X h v p i t ht]
theorem outMass (X : List F) (h : space X) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) (i : Point F) :
    grid X (output X p D i) = m * X.length := by
  unfold output
  rw [exchange]
  simp only [gridFactor,hd.2]
  simp only [Nat.mul_comm _ m, gridFactor, (normalized X h p).1]
section Events
omit [DecidableEq F] [Lean.Grind.CommRing F]
theorem complement (X : List F) (f : Point F → Nat) (B : Point F → Bool) :
    event X f B + event X f (fun t => !(B t)) = grid X f := by
  unfold event
  rw [← gridAdd]
  apply congrArg (grid X)
  funext t
  cases e : B t <;> simp [e]
theorem eventDom (X : List F) (r : Nat) (f g : Point F → Nat) (B : Point F → Bool)
    (h : ∀ t, r * g t ≤ f t) : r * event X g B ≤ event X f B := by
  unfold event
  rw [← gridFactor]
  apply gridMono
  intro t
  cases e : B t <;> simp [h]
theorem losses (X : List F) (r : Nat) (f g : Point F → Nat) (B : Point F → Bool)
    (hq : r ≤ X.length) (hg : grid X g = X.length) (hf : grid X f = X.length * X.length)
    (h : ∀ t, r * g t ≤ f t) :
    event X f B ≤ X.length * event X g B + (X.length - r)*X.length ∧
    X.length * event X g B ≤ event X f B + (X.length - r)*X.length := by
  have oneSide (E : Point F → Bool) :
      X.length * event X g E ≤ event X f E + (X.length - r)*X.length := by
    have sub := complement X g E
    rw [hg] at sub
    have rle : event X g E ≤ X.length := by omega
    have v := Nat.mul_le_mul_left (X.length-r) rle
    have u := Nat.add_le_add (eventDom X r f g E h) v
    rw [← Nat.add_mul, Nat.add_sub_of_le hq] at u
    exact u
  have p := oneSide (fun t => !(B t))
  have u := complement X g B
  rw [hg] at u
  have v := congrArg (fun n => X.length*n) u
  rw [Nat.mul_add] at v
  have w := complement X f B
  rw [hf] at w
  exact ⟨by omega,oneSide B⟩
end Events
theorem upper (X : List F) (h : space X) (v : F) (p : Bool) :
    within X p X.length (mix X p v) ((X.length - roots X v) * X.length) := by
  intro i B
  exact losses X (roots X v) _ _ B (fits X v) ((normalized X h (!p)).1 i)
    (outMass X h p _ _ (mixer X h v p) i) (retained X h v p i)
theorem existsOptimal (X : List F) (h : space X) : ∃ v, optimal X v := by
  have arg (L : List F) : ∃ v : F, ∀ w ∈ L, roots X w ≤ roots X v := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons x L ih =>
      obtain ⟨v,hv⟩ := ih
      by_cases e : roots X x ≤ roots X v
      · refine ⟨v, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact e
        · exact hv w hw
      · refine ⟨x, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Nat.le_refl _
        · have := hv w hw
          omega
  obtain ⟨v,hv⟩ := arg X
  exact ⟨v,fun w => hv w (h.2.1 w)⟩
theorem ringGap (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) :
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p v) ∧
    (∀ i t, through (!p) i t → output X p (mix X p v) i t = roots X v) ∧
    within X p X.length (mix X p v) ((X.length - roots X v) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (roots X v * m) ∧
      failureEvent X p m D ((X.length - roots X v) * m) := by
  exact ⟨normalized X h p, normalized X h (!p), pairTies p, mixer X h v p,
    retainedExact X h v p, upper X h v p,
    fun m D hd => ⟨aggregate X h v hv p m D hd, lower X h v hv p m D hd⟩⟩
theorem fieldRoots (X : List F) (h : fieldList X) : roots X 1 = 2 ∧ optimal X 1 := by
  have split (x v : F) : x*(x-v) = 0 ↔ x = 0 ∨ x = v := by
    constructor
    · intro z
      rcases h.2 _ _ z with e|e <;> grind
    · rintro (e|e) <;> grind
  have two (v : F) :
      total X (fun x => (if x = 0 then 1 else 0) + (if x = v then 1 else 0)) = 2 := by
    rw [splitSum, singleton X h.1.1 _ (h.1.2.1 _), singleton X h.1.1 _ (h.1.2.1 _)]
  have count : roots X 1 = 2 := by
    rw [← two 1]
    unfold roots
    apply congrArg (total X)
    funext x
    have ne : (1 : F) ≠ 0 := h.1.2.2.2
    simp only [split]
    split <;> split <;> split <;> grind
  refine ⟨count, ?_⟩
  intro w
  rw [count, ← two w]
  apply sumMono
  intro x
  simp only [split]
  split <;> split <;> split <;> grind
theorem fieldGap (X : List F) (h : fieldList X) (p : Bool) :
    roots X 1 = 2 ∧ optimal X 1 ∧
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p 1) ∧
    within X p X.length (mix X p 1) ((X.length - 2) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (2*m) ∧
      failureEvent X p m D ((X.length - 2) * m) := by
  obtain ⟨e, opt⟩ := fieldRoots X h
  have result := ringGap X h.1 1 opt p
  rw [e] at result
  obtain ⟨a,b,c,d,_,f,g⟩ := result
  exact ⟨e,opt,a,b,c,d,f,g⟩
set_option maxRecDepth 2048 in
theorem inverse101 : ∀ x : Fin 101, x ≠ 0 → (x^99)*x = 1 := by decide
theorem list101 : fieldList axis101 := by
  refine ⟨⟨List.nodup_finRange _, fun a => List.mem_finRange a, ?_, by decide⟩, ?_⟩
  · simp [axis101]
  · intro x y e
    by_cases h : x = 0
    · exact .inl h
    have i := inverse101 x h
    have h1 : ((x^99)*x)*y = (x^99)*(x*y) := by grind
    rw [i, e] at h1
    right
    grind
omit [DecidableEq F] in
theorem enumeration (X : List F) (h : space X) :
    (points X).Nodup ∧ (∀ i : Point F, i ∈ points X) ∧ (points X).length = X.length * X.length := by
  refine ⟨?_, ?_, ?_⟩
  · unfold points List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne e => ne (congrArg Prod.snd e)) h.1
    · refine List.Pairwise.imp ?_ h.1
      intro a b ne i hi j hj eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
      exact ne (congrArg Prod.fst eq)
  · rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a, h.2.1 a, List.mem_map.mpr ⟨b,h.2.1 b,rfl⟩⟩
  · simp only [points,List.length_flatMap,List.length_map]
    exact constSum X X.length
omit [DecidableEq F] [Lean.Grind.CommRing F] in
theorem doubleCount {A : Type} (ys : List A) :
    2 * pairCount ys + ys.length = ys.length * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [pairCount, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul,Nat.mul_one]
    omega
theorem example101 (p : Bool) :
    (points axis101).Nodup ∧ (∀ i : Point (Fin 101), i ∈ points axis101) ∧
    (points axis101).length = 10201 ∧ pairCount (points axis101) = 52025100 ∧
    experiment axis101 p ∧ experiment axis101 (!p) ∧
    (∀ i j : Point (Fin 101), ties p i j) ∧
    stochastic axis101 101 (mix axis101 p 1) ∧
    within axis101 p 101 (mix axis101 p 1) (99 * 101) ∧
    ∀ m D, stochastic axis101 m D →
      averageHits axis101 p D ≤ 10201 * (2*m) ∧
      failureEvent axis101 p m D (99 * m) := by
  have size : axis101.length = 101 := List.length_finRange
  have e := (fieldGap axis101 list101 p).2.2
  rw [size] at e
  obtain ⟨nd,all,card⟩ := enumeration axis101 list101.1
  rw [size] at card
  have pairs := doubleCount (points axis101)
  rw [card] at pairs
  have count (n : Nat) (eq : 2*n + 101*101 = 101*101*(101*101)) : n = 52025100 := by omega
  exact ⟨nd,all,card,count _ pairs,e⟩
theorem example6 (p : Bool) :
    roots axis6 1 = 4 ∧ optimal axis6 1 ∧
    experiment axis6 p ∧ experiment axis6 (!p) ∧
    (∀ i j : Point (Fin 6), ties p i j) ∧
    stochastic axis6 6 (mix axis6 p 1) ∧
    within axis6 p 6 (mix axis6 p 1) (2 * 6) ∧
    ∀ m D, stochastic axis6 m D →
      averageHits axis6 p D ≤ 36 * (4*m) ∧
      failureEvent axis6 p m D (2 * m) := by
  have base : space axis6 := by
    exact ⟨List.nodup_finRange _, fun x => List.mem_finRange x, by simp [axis6], by decide⟩
  have count : roots axis6 1 = 4 := by decide
  have opt : optimal axis6 1 := by unfold optimal; decide
  have size : axis6.length = 6 := List.length_finRange
  have result := ringGap axis6 base 1 opt p
  rw [size,count] at result
  obtain ⟨a,b,c,d,_,f,g⟩ := result
  exact ⟨count,opt,a,b,c,d,f,g⟩
section Weighted
omit [DecidableEq F] [Lean.Grind.CommRing F]
variable {A B : Type}
theorem wzero (X : List A) : wsum X (fun _ => (0 : R)) = 0 := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    change (0 : R) + wsum X (fun _ => (0 : R)) = 0
    rw [ih, Lean.Grind.Semiring.add_zero]
theorem wadd (X : List A) (f g : A → R) :
    wsum X (fun x => f x + g x) = wsum X f + wsum X g := by
  induction X with
  | nil => simp [wsum]; grind
  | cons a X ih =>
    simp only [wsum,List.map_cons,List.sum_cons] at *
    grind
theorem wswap (X : List A) (Y : List B) (f : A → B → R) :
    wsum X (fun x => wsum Y (f x)) = wsum Y (fun y => wsum X (fun x => f x y)) := by
  induction X with
  | nil => exact (wzero Y).symm
  | cons x X ih =>
    change wsum Y (f x) + wsum X (fun a => wsum Y (f a)) =
      wsum Y (fun b => f x b + wsum X (fun a => f a b))
    rw [ih, wadd]
theorem planeSwap (X : List F) (Y : List B) (f : Point F → B → R) :
    plane X (fun i => wsum Y (f i)) = wsum Y (fun b => plane X (fun i => f i b)) := by
  unfold plane
  rw [wswap Y X]
  exact congrArg (wsum X) (funext fun x => wswap X Y (fun y b => f (x,y) b))
theorem planeExchange (X : List F) (f : Point F → Point F → R) :
    plane X (fun i => plane X (f i)) = plane X (fun j => plane X (fun i => f i j)) := by
  change plane X (fun i => wsum X (fun x => wsum X (fun y => f i (x,y)))) =
    wsum X (fun x => wsum X (fun y => plane X (fun i => f i (x,y))))
  rw [planeSwap]
  exact congrArg (wsum X) (funext fun x => planeSwap X X (fun i y => f i (x,y)))
theorem wcopies (X : List A) (f : A → Nat) (w : R) :
    wsum X (fun i => f i • w) = total X f • w := by
  induction X with
  | nil =>
    change (0 : R) = (0 : Nat) • w
    grind
  | cons a X ih =>
    change f a • w + wsum X (fun i => f i • w) = (f a + total X f) • w
    rw [ih]
    grind
theorem planeCopies (X : List F) (f : Point F → Nat) (w : R) :
    plane X (fun i => f i • w) = grid X f • w := by
  simp only [plane,grid,wcopies]
theorem wscale (X : List A) (n : Nat) (f : A → R) :
    wsum X (fun x => n • f x) = n • wsum X f := by
  induction X with
  | nil => change (0 : R) = n • (0 : R); grind
  | cons x X ih =>
    change n • f x + wsum X (fun y => n • f y) = n • (f x + wsum X f)
    rw [ih, Lean.Grind.NatModule.nsmul_add]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [Std.LawfulOrderLT R] in
theorem wmono (X : List A) (f g : A → R) (h : ∀ x, f x ≤ g x) :
    wsum X f ≤ wsum X g := by
  induction X with
  | nil => exact Std.le_refl _
  | cons x X ih => exact Lean.Grind.OrderedAdd.add_le_add (h x) ih
theorem wstrict (X : List A) (ne : 0 < X.length) (f g : A → R) (h : ∀ x, f x < g x) :
    wsum X f < wsum X g := by
  cases X with
  | nil => simp at ne
  | cons x X =>
    have r := wmono X f g (fun a => by have := h a; grind)
    have s := h x
    change f x + wsum X f < g x + wsum X g
    grind
omit [Std.LawfulOrderLT R] in
theorem planeMono (X : List F) (f g : Point F → R) (h : ∀ i, f i ≤ g i) :
    plane X f ≤ plane X g :=
  wmono _ _ _ (fun x => wmono _ _ _ (fun y => h (x,y)))
theorem planeStrict (X : List F) (ne : 0 < X.length) (f g : Point F → R) (h : ∀ i, f i < g i) :
    plane X f < plane X g :=
  wstrict _ ne _ _ (fun x => wstrict _ ne _ _ (fun y => h (x,y)))
omit [Std.LawfulOrderLT R] in
theorem scaleMono (n m : Nat) (w : R) (hn : n ≤ m) (hw : 0 ≤ w) :
    n • w ≤ m • w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Lean.Grind.NatModule.add_nsmul]
  have pos := Lean.Grind.OrderedAdd.nsmul_nonneg (k := k) hw
  have e := Lean.Grind.OrderedAdd.add_le_add (Std.le_refl (n • w)) pos
  rw [Lean.Grind.Semiring.add_zero] at e
  exact e
end Weighted
theorem groupWeights (X : List F) (p : Bool) (K : Point F → Point F → R) :
    plane X (hitWeight X p K) = plane X (fun s => plane X (fun t =>
      grid X (fun i => row p i s * row (!p) i t) • K s t)) := by
  have entry (s t i : Point F) :
      (if through p i s && through (!p) i t then K s t else 0) =
      (row p i s * row (!p) i t) • K s t := by
    cases hs : through p i s <;> cases ht : through (!p) i t <;>
      simp [row,hs,ht] <;> grind
  unfold hitWeight
  rw [planeExchange]
  apply congrArg (plane X)
  funext s
  rw [planeExchange]
  simp only [entry, planeCopies]
theorem arbitraryWeights [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    [Lean.Grind.OrderedRing R] (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool)
    (K : Point F → Point F → R) (nonneg : ∀ s t, 0 ≤ K s t) (unit : ∀ s, plane X (K s) = 1) :
    plane X (hitWeight X p K) ≤ plane X (fun _ => roots X v • (1 : R)) ∧
    ∃ i, hitWeight X p K i ≤ roots X v • (1 : R) := by
  have per (s : Point F) :
      plane X (fun t => grid X (fun i => row p i s * row (!p) i t) • K s t) ≤
      roots X v • (1 : R) := by
    have z := planeMono X _ _ (fun t =>
      scaleMono _ _ (K s t) (overlapBound X h v hv p s t) (nonneg s t))
    have e : plane X (fun t => roots X v • K s t) = roots X v • (1 : R) := by
      calc
        _ = roots X v • plane X (K s) := by simp only [plane, wscale]
        _ = _ := by rw [unit]
    rw [e] at z
    exact z
  have all : plane X (hitWeight X p K) ≤ plane X (fun _ => roots X v • (1 : R)) := by
    rw [groupWeights]
    exact planeMono X _ _ per
  refine ⟨all, ?_⟩
  apply Classical.byContradiction
  intro none
  have large (i : Point F) : roots X v • (1 : R) < hitWeight X p K i := by
    have below : ¬ hitWeight X p K i ≤ roots X v • (1 : R) := fun hi => none ⟨i,hi⟩
    grind
  have strict := planeStrict X (Nat.lt_of_lt_of_le (by decide) h.2.2.1)
    (fun _ => roots X v • (1 : R)) (hitWeight X p K) large
  grind
end TwoGraphs
