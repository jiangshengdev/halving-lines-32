module
public import H32.Close78
public import H32.Ten78
public import H32.Full11
public import H32.Ban11
@[expose] public section

/-! Two unconditional exclusions for the dry projections. The proof
depends on the validated 11-label books and the 9- and 10-label masks. -/
namespace H30.Dry

theorem closed78 : DryClosed78 :=
  ⟨fun d => no_eleven78 d Cert.Full11.bound Cert.Ban11.bound,fun d => no_ten78 d⟩

end H30.Dry
