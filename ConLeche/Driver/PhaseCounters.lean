module

/-!
# Instructions and cycles per phase (diagnostic builds only)

The phase clock marks a run's three phase boundaries and its end; at each mark the C side
(`phase-counters.c`) records the clock's reading with the process's instruction and cycle counts so
far, every thread included (`proc_pid_rusage` on macOS; unavailable elsewhere). The statistics then
print `phases-instructions:` and `phases-cycles:` beside `phases-ms:`, over the same boundaries.
-/

@[expose] public section

namespace ConLeche.Driver.PhaseCounters

/-- Record the next mark: the clock's reading `ms` and the counts now. -/
@[extern "con_leche_phase_mark"] opaque mark (ms : UInt64) : BaseIO Unit

/-- Mark `slot`'s clock reading (`kind` 0), instructions (1) or cycles (2); `UInt64.size - 1` if none. -/
@[extern "con_leche_phase_get"] opaque get (slot kind : UInt32) : BaseIO UInt64

/-- The monotonic clock in milliseconds, marked. -/
def monoMsNow : BaseIO Nat := do
  let t ← IO.monoMsNow
  mark t.toUInt64
  pure t

/-- The two lines over the phases `t0 … tIndex … tParse … tEnd`, from the first four marks, which
must be those four clock readings; otherwise `phases-instructions: unavailable`. -/
def lines (t0 tIndex tParse tEnd : Nat) : BaseIO (List String) := do
  let none' : UInt64 := (0 : UInt64) - 1
  let ms ← [0, 1, 2, 3].mapM (get · 0)
  let ins ← [0, 1, 2, 3].mapM (get · 1)
  let cyc ← [0, 1, 2, 3].mapM (get · 2)
  if ms != [t0, tIndex, tParse, tEnd].map Nat.toUInt64 || ins.contains none' || cyc.contains none' then
    return ["phases-instructions: unavailable"]
  let line (name : String) (c : List UInt64) : String := match c with
    | [a, b, d, e] =>
      s!"phases-{name}: frontend-and-prepare={b - a} jobs-index={d - b} check={e - d}"
    | _ => s!"phases-{name}: unavailable"
  return [line "instructions" ins, line "cycles" cyc]

end ConLeche.Driver.PhaseCounters
