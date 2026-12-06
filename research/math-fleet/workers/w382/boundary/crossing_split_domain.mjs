export function projectedDownset(keys) {
  const flags=new Uint8Array(2**22);
  for (const row of keys) flags[row.early]=1;
  for(let bit=1;bit<flags.length;bit*=2) for(let base=0;base<flags.length;base+=bit*2)
    for(let i=base;i<base+bit;i++) flags[i]|=flags[i+bit];
  return flags;
}

