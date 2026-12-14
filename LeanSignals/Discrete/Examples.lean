import LeanSignals.Discrete.SignalT

namespace LeanSignals.Discrete

def SignalT.sum {m : Type → Type} {α : Type} [Monad m] (s : SignalT m α) (add : α → α → α) : SignalT m α := fun t ↦ do
  match t with
    | Nat.zero => s 0
    | Nat.succ t2 =>  (add (← s t)) <$> ((SignalT.sum s add) t2)

def adder : SignalT Id Nat := fun t ↦ t

#eval SignalT.sum adder (fun x y ↦ x + y) 6

-- A list of temperature sensors, one per zone:
def bedroom : Signal Float := fun t => 20.0 + Float.sin t.toFloat
def kitchen : Signal Float := fun t => 21.0 + Float.cos t.toFloat
def lvingrm : Signal Float := fun t => 19.5 + 0.5 * Float.sin (2 * t.toFloat)

def ctof (sc : Signal Float) : Signal Int32 :=
  (fun c => (c * 9./5. + 32).round.toInt32) <$> sc

#eval ctof bedroom 3

def bedroomSimulator {m : Type → Type} (t : Nat) : m Float → Float := fun _ ↦ (20.0 + Float.sin t.toFloat)
def kitchenSimulator {m : Type → Type} (t : Nat) : m Float → Float := fun _ => 21.0 + Float.cos t.toFloat
def lvingroomSimulator {m : Type → Type} (t : Nat) : m Float → Float := fun _ => 19.5 + 0.5 * Float.sin (2 * t.toFloat)


def String.toFloat? (s : String) : Option Float := do
  let mut s := s
  let mut sign := false
  if let some s' := s.dropPrefix? '-' then
    sign := true
    s := s'.copy
  if let some (n, esign, e) := Lean.Syntax.decodeScientificLitVal? s then
    let res := Float.ofScientific n esign e
    return if sign then -res else res
  else if let some n := Lean.Syntax.decodeNatLitVal? s then
    let res := Float.ofNat n
    return if sign then -res else res
  else none

/-
Lean4 requires all functions to terminate. If we mark a function partial, we bypass
the termination checker. This is good for doing I/O, but it means we cannot unfold
its definition into proofs.
-/
partial def ask : SignalT IO Float := fun t ↦ do
  IO.println s!"Enter the temperature at time {t}"
  let inputStream ← IO.getStdin
  let value ← inputStream.getLine
  match (String.toFloat? value) with
    | Option.none => {do
          IO.println "Cannot parse. Enter again."
          ask t
      }
    | Option.some number => pure number

def map2 {m : Type → Type} [Applicative m] (f: α → β → γ) (s1 : SignalT m α) (s2 : SignalT m β) : SignalT m γ :=
  fun t => (Functor.map f (s1 t)) <*> (s2 t)

def avg (x y : Float) : Float := (x + y) / 2.0
def hallway {m :Type → Type} : SignalT m Float := map2 avg bedroom kitchen

end LeanSignals.Discrete
