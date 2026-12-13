#!/usr/bin/env python3
"""Reconcile replay output by module, without hiding a host-killed chunk.

Use only logs from the *same* fresh build output, with its source hash
manifest unchanged. A log that contains a failed module can be kept as
audit evidence; that module is unverified unless a separate successful
replay of its exact compiled declaration environment is also present.
"""
import pathlib, re, sys
if len(sys.argv)<3:
    raise SystemExit('usage: verify_final_logs.py ORDER LOG [LOG ...]')
order=pathlib.Path(sys.argv[1]).read_text().splitlines()
rows={}
for s in sys.argv[2:]:
    p=pathlib.Path(s)
    txt=p.read_text()
    for m, n, n2, t in re.findall(
        r'^Replay (\S+): (\d+) safe declarations\n'
        r'Replay OK: 1 modules, (\d+) safe declarations, (\d+) theorem declarations',
        txt, re.M,
    ):
        if n!=n2:
            raise SystemExit(f'inconsistent declaration count in {p.name}: {m}')
        this=(int(n),int(t))
        if m in rows and rows[m][:2]!=this:
            raise SystemExit(f'conflicting audit results for {m}')
        rows[m]=(*this,p.name)
missing=[k for k in order if k not in rows]
print('module\tsafe_declarations\ttheorems_including_generated\tlog')
for k in order:
    if k in rows: print(k,*rows[k],sep='\t')
if missing:
    print(f'INCOMPLETE {len(order)-len(missing)}/{len(order)}; missing: {", ".join(missing)}',file=sys.stderr)
    raise SystemExit(1)
print('TOTAL',sum(rows[k][0] for k in order),sum(rows[k][1] for k in order),
      'complete source-matched replay',sep='\t')
