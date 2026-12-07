export function replayLeftPlans(profileRows,p,k,shape) {
  const accepted=[],rows=[];
  for(const [fixed,encoded] of profileRows) {
    let spread=0n;
    for(let j=0;j<23-p;j++)if(fixed&(1<<j))spread|=1n<<BigInt(2*j+p);
    let code=BigInt(encoded);
    const groups=[];
    while(code) {
      const token=Number(code%8192n);code/=8192n;
      if(token>=4096){const i=token-4096;if(i>=45)throw Error('invalid singleton');groups.push([i]);}
      else{
        const a=token>>5,d=token%32,sites=[a,a+d,a+2*d,a+3*d];
        if(!d||sites[3]>=45)throw Error('bad progression');
        const g=sites.filter(j=>!(spread&(1n<<BigInt(j))));
        if(g.length!==2)throw Error('bad matching certificate');groups.push(g);
      }
    }
    const flat=groups.flat().sort((a,b)=>a-b);
    if(flat.length!==22+p||flat.some((j,i)=>j!==2*i+1-p))throw Error('parity partition mismatch');
    let nodes=0,hits=0;
    function clean(w){for(let d=1n;3n*d<45n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true;}
    function visit(i,target,w) {
      nodes++;if(!target){if(!shape.includes(Number(w)))throw Error('unlisted profile');accepted.push(Number(w));hits++;return;}
      if(groups.length-i<target)return;
      if(groups.length-i>target)visit(i+1,target,w);
      for(const j of groups[i]){const v=w|1n<<BigInt(j);if(clean(v))visit(i+1,target-1,v);}
    }
    visit(0,23-k,spread);rows.push({fixed,nodes,hits});
  }
  accepted.sort((a,b)=>a-b);
  if(JSON.stringify(accepted)!==JSON.stringify(shape))throw Error('profile enumeration is not exact');
  return rows;
}