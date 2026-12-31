"""Turn packed tables into data-only Lean modules. No executable code in input."""
import sys
from pathlib import Path
import numpy as np

def encode(path, kind, out):
    if not path.stat().st_size or path.stat().st_size % 4:
        raise ValueError("empty or partial word")
    names = []
    with path.open('rb') as src:
        while True:
            words = np.fromfile(src, dtype='<u4', count=2**22)
            if not len(words):
                break
            digits = np.empty((len(words),5), dtype=np.uint8)
            for k in range(5):
                digits[:,k] = words % 85 + 33
                words //= 85
            assert not words.any()
            name = f'{kind}{len(names):03d}'
            with (out/(name+'.txt')).open('xb') as f:
                digits.tofile(f)
            names.append(name)
    return names

def run(inp, out):
    out.mkdir(exist_ok=False)
    a = encode(inp/'proof.bin','matrix',out)
    b = encode(inp/'pratt.bin','primes',out)
    names = a + b
    mods = []
    for i in range(0,len(names),4):
        mod = f'Block{i//4:03d}'
        mods.append(mod)
        with (out/(mod+'.lean')).open('x') as f:
            print('import Init\nnamespace Sigma4.Certificate',file=f)
            for name in names[i:i+4]:
                print(f'def {name} : String := include_str "{name}.txt"',file=f)
            print('end Sigma4.Certificate',file=f)
    with (out/'Data.lean').open('x') as f:
        for mod in mods:
            print('import Certificate.'+mod,file=f)
        print('\nnamespace Sigma4.Certificate',file=f)
        for name,arr in [('matrix',a),('primes',b)]:
            print(f'def {name} : Array String := #[{", ".join(arr)}]',file=f)
        print('end Sigma4.Certificate',file=f)
    print(len(a),'matrix chunks,',len(b),'primality chunks')

if __name__ == '__main__':
    run(Path(sys.argv[1]), Path(sys.argv[2]))
