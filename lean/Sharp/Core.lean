module

public import Sharp.SparseP9_9_9
public import Sharp.SparseP9_8_10
public import Sharp.SparseP10_9_8
public import Sharp.B9_9_9
public import Sharp.W5_12_10
public import Sharp.W6_12_9
public import Sharp.W6_11_10
public import Sharp.W7_12_8
public import Sharp.W7_11_9
public import Sharp.W7_10_10
public import Sharp.W8_12_7
public import Sharp.W8_11_8
public import Sharp.W8_10_9
public import Sharp.W9_12_6
public import Sharp.W9_11_7
public import Sharp.W9_10_8
public import Sharp.W10_12_5
public import Sharp.W10_11_6
public import Sharp.W10_10_7
public import Sharp.DryResult

@[expose] public section

namespace H30.Cert
theorem core : H30.Dry.Core := ⟨
  W5_12_10.bound,
  W6_12_9.bound,
  W6_11_10.bound,
  W7_12_8.bound,
  W7_11_9.bound,
  W7_10_10.bound,
  W8_12_7.bound,
  W8_11_8.bound,
  W8_10_9.bound,
  W9_12_6.bound,
  W9_11_7.bound,
  W9_10_8.bound,
  W9_9_9.bound,
  W10_12_5.bound,
  W10_11_6.bound,
  W10_10_7.bound,
  W10_9_8.bound,
  Sparse.P9_8_10.m9_8_10,
  Sparse.P10_9_8.m10_9_8,
  Sparse.P9_9_9.top,
  Sparse.P9_9_9.next,
  B9_9_9.bound⟩

end H30.Cert
