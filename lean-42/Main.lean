import MarksCheck
open Marks SqCheck

def showInts (a : Array Int) : String := " ".intercalate (a.toList.map toString)

def worst (e : Env) (t : Tile) (ax v : Nat) : Int := Id.run do
  let mut w : Int := -1000000000
  for a in [0:e.geo.K] do
    for p in (t.getD a noCell).pts do
      let d := (((coord ax p : Nat) : Int) - v).natAbs + (t.getD a noCell).r
      w := max w ((d : Int) - e.dep.getD a 0)
  return w

/-- Follow a tree to the first end that fails, and say why. -/
partial def followed (e : Env) (on : Array Bool) (st : State) (ops : List Op) (n : Nat) : IO (Option (List Op × Nat)) := do
  match ops with
  | [] => IO.println s!"  no end at {n}"; return none
  | .pair j is :: rest => followed e on (pairStep e st j is) rest (n + 1)
  | .crop ax v1 v2 six js :: rest =>
    unless crowd e on st (e.seats - 1) ax v1 six && crowd e on st (e.seats - 1) ax v2 six do
      IO.println s!"  crop fails at {n}: short by {six.map fun i => (worst e (st.getD i #[]) ax v1, worst e (st.getD i #[]) ax v2)}"
    followed e on (cropStep e on st ax v1 v2 six js) rest (n + 1)
  | .dead i :: rest =>
    if isDead (st.getD i #[]) then return some (rest, n + 1)
    let left := (st.getD i #[]).filter (!·.pts.isEmpty)
    IO.println s!"  dead {i} fails at {n}: bins left {left.size}"
    for c in left.toList.take 4 do IO.println s!"    r {c.r} {repr c.pts}"
    return none
  | .full ax v s :: rest =>
    if crowd e on st e.seats ax v s then return some (rest, n + 1)
    IO.println s!"  full fails at {n}: short by {s.map fun i => worst e (st.getD i #[]) ax v}"
    return none
  | .part i ax v :: rest =>
    let mut r := rest
    let mut m := n + 1
    for w in [0, 1, 2] do
      match ← followed e on (st.modify i fun t => part e t ax v w) r m with
      | none => return none
      | some (r', m') => r := r'; m := m'
    return some (r, m)
  | .halve i ax v :: rest =>
    let mut r := rest
    let mut m := n + 1
    for w in [0, 1] do
      match ← followed e on (st.modify i fun t => halve t ax v w) r m with
      | none => return none
      | some (r', m') => r := r'; m := m'
    return some (r, m)

def main (a : List String) : IO UInt32 := do
  match a with
  | "dump" :: setup :: out :: _ =>
    let s := readSetup (← IO.FS.readFile setup)
    match mkEnv s with
    | none => IO.println "set-up rejected"; return 1
    | some e =>
      let h ← IO.FS.Handle.mk out .write
      h.putStrLn (showInts (e.kap.map Int.ofNat))
      h.putStrLn (showInts (e.dep.map Int.ofNat))
      for d in e.dirs do h.putStrLn s!"{d.vec.1} {d.vec.2} {d.R}"
      for r in e.sup do h.putStrLn (showInts (r.map Int.ofNat))
      let t0 ← IO.monoMsNow
      for t in firstState e do
        for c in t do
          h.putStrLn (showInts ((#[c.r] ++ (c.pts.flatMap fun p => [p.x, p.y]).toArray).map Int.ofNat))
      IO.println s!"first polygons {(← IO.monoMsNow) - t0} ms"
      return 0
  | "check" :: setup :: files =>
    let s := readSetup (← IO.FS.readFile setup)
    match mkEnv s with
    | none => IO.println "set-up rejected"; return 1
    | some e =>
      let st := firstState e
      let mut bad := 0
      for f in files do
        for (u, ops) in readTrees (← IO.FS.readFile f) do
          let t0 ← IO.monoMsNow
          let ok := closes e st u ops
          IO.println s!"{u} {if ok then "closed" else "REJECTED"} ops {ops.length} ms {(← IO.monoMsNow) - t0}"
          unless ok do
            bad := bad + 1
            let _ ← followed e (inPlay e.marks.size u) st ops 0
          (← IO.getStdout).flush
      return if bad == 0 then 0 else 1
  | _ => IO.println "marks dump SETUP OUT | marks check SETUP TREES..."; return 2
