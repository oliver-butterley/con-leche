/* Instruction and cycle counts at the phase marks of a run, for diagnostics only (`ConLeche/Driver/PhaseCounters.lean`).

   On macOS: `proc_pid_rusage` with `RUSAGE_INFO_V4`, whose `ri_instructions` and `ri_cycles` are the counts of every thread of
   the process so far, the figures `/usr/bin/time -l` reports. Elsewhere the counts are unavailable. The C compiler that comes
   with Lean has no system headers, so the one structure and the one function needed are declared here, from the macOS SDK's
   `<sys/resource.h>` and `<libproc.h>`. Nor is `lean.h` on its path, so the two functions use only scalars: Lean v4.37
   compiles `BaseIO` externs without the world argument, returning the value itself, and `()` boxed is the pointer 1. */

typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
#define UINT64_MAX 0xffffffffffffffffULL

#define SLOTS 16
#define UNAVAILABLE UINT64_MAX

static uint64_t slot_ms[SLOTS], slot_ins[SLOTS], slot_cyc[SLOTS];
static uint32_t used = 0;

#if defined(__APPLE__)
struct rusage_info_v4 {
  uint8_t ri_uuid[16];
  uint64_t ri_user_time, ri_system_time, ri_pkg_idle_wkups, ri_interrupt_wkups, ri_pageins, ri_wired_size, ri_resident_size,
    ri_phys_footprint, ri_proc_start_abstime, ri_proc_exit_abstime, ri_child_user_time, ri_child_system_time,
    ri_child_pkg_idle_wkups, ri_child_interrupt_wkups, ri_child_pageins, ri_child_elapsed_abstime, ri_diskio_bytesread,
    ri_diskio_byteswritten, ri_cpu_time_qos_default, ri_cpu_time_qos_maintenance, ri_cpu_time_qos_background,
    ri_cpu_time_qos_utility, ri_cpu_time_qos_legacy, ri_cpu_time_qos_user_initiated, ri_cpu_time_qos_user_interactive,
    ri_billed_system_time, ri_serviced_system_time, ri_logical_writes, ri_lifetime_max_phys_footprint, ri_instructions,
    ri_cycles, ri_billed_energy, ri_serviced_energy, ri_interval_max_phys_footprint, ri_runnable_time;
};
extern int proc_pid_rusage(int pid, int flavor, void *buffer);
extern int getpid(void);

static int counts(uint64_t *ins, uint64_t *cyc) {
  struct rusage_info_v4 ri;
  if (proc_pid_rusage(getpid(), 4 /* RUSAGE_INFO_V4 */, &ri) != 0 || ri.ri_instructions == 0) return 0;
  *ins = ri.ri_instructions;
  *cyc = ri.ri_cycles;
  return 1;
}
#else
static int counts(uint64_t *ins, uint64_t *cyc) { (void)ins; (void)cyc; return 0; }
#endif

/* The next mark: the clock's reading `ms` and the counts now. Marks after the sixteenth are dropped. */
void *con_leche_phase_mark(uint64_t ms) {
  if (used < SLOTS) {
    uint64_t ins = UNAVAILABLE, cyc = UNAVAILABLE;
    if (!counts(&ins, &cyc)) ins = cyc = UNAVAILABLE;
    slot_ms[used] = ms; slot_ins[used] = ins; slot_cyc[used] = cyc;
    used++;
  }
  return (void *)1;
}

/* Mark `slot`'s clock reading (`kind` 0), instructions (1) or cycles (2); `UINT64_MAX` if there is no such mark or no count. */
uint64_t con_leche_phase_get(uint32_t slot, uint32_t kind) {
  uint64_t v = UNAVAILABLE;
  if (slot < used) v = kind == 0 ? slot_ms[slot] : kind == 1 ? slot_ins[slot] : kind == 2 ? slot_cyc[slot] : UNAVAILABLE;
  return v;
}
