"""Optional regeneration. Write three collections of trees in one gzip file."""
from gzip import GzipFile
from io import TextIOWrapper
from sys import argv
from pathlib import Path
import triangle4,triangle5,pair5
if __name__=='__main__':
    dest=Path(argv[1] if len(argv)>1 else 'rebuilt.gz')
    assert dest.resolve().is_relative_to(Path.cwd())
    with dest.open('xb') as f:
        with GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g:
            with TextIOWrapper(g,encoding='ascii') as proof:
                for script in (triangle4,triangle5,pair5):
                    script.run(proof)
