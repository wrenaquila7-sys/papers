import importlib.util
import os
import resource
import sys
from flint import ctx
ctx.threads = 1
print(sys.version, "priority", os.getpriority(os.PRIO_PROCESS,0), "address space", resource.getrlimit(resource.RLIMIT_AS))
for name in ("scipy","numpy","flint","mpmath","highspy","sympy"):
    print(name, importlib.util.find_spec(name) is not None)
