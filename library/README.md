# Namespaced Lean release

This package republishes the completed tablet declarations under the unique
namespace and module prefix `EntropyMethodsFormalization`. It is generated
from the checked sources in `../formalization/Tablet/` so that downstream
projects with their own `Tablet` library can import the results without a
module-name collision.

For example:

```lean
import EntropyMethodsFormalization.BregmanMinc

#check EntropyMethodsFormalization.BregmanMinc
```

A downstream Lake project can pin this repository and select the `library`
subdirectory. The release uses Lean `v4.30.0-rc1` and Mathlib commit
`a090f46da78e9af11fee348cd7ee47bf8dd219d2`.

The original paired Lean/TeX tablet and all Trellis verification reports
remain authoritative. This directory changes only module and declaration
namespacing; it does not change theorem statements or proof bodies.
