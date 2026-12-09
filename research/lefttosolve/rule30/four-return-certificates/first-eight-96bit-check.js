'use strict';
function readEarly(shard,rank40){
  const T=2**36,table=new Map(shard.snapshots.map(s=>[s.requested,s])),mask=(1n<<96n)-1n;
  function state(t,start){
    const s=table.get(t),slot=shard.lane_starts.indexOf(start&255);
    if(!s||slot<0)throw Error('missing layer');
    const pair=s.group[slot],encoded=pair>>>8,high=start>>>8;
    let mapped=high;
    for(let i=0;i<4;i++)mapped^=((encoded>>((1<<i)-1+(high%2**i)))&1)<<i;
    let y=BigInt('0x'+s.lower)|(BigInt((pair&255)+256*mapped)<<84n);
    for(let tick=s.aligned;tick<s.requested;tick++)y^=(y<<1n)|(y<<2n);
    return y&mask;
  }
  const starts=[0],rows=[];
  for(let i=0;i<8;i++){
    const a=starts[i];for(const n of rank40.filter(x=>i*T<=x&&x<(i+1)*T)){
      let v=state(n%T,a),j=0;const hex=v.toString(16);
      for(;j<48;j++){if(v>>BigInt(2*j+1)&1n)break;v^=(v<<1n)|(v<<2n);}
      rows.push([n,j<48?j:null,hex]);
    }starts.push(Number(state(T,a)>>84n));
  }
  return{starts,rows};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
  const report=read(process.argv[4]),s=readEarly(read(process.argv[2]),read(process.argv[3]).results.find(r=>r.rank===40).residues);
  if(JSON.stringify(s.starts)!==JSON.stringify(report.known_96bit_base_suffixes)||JSON.stringify(s.rows)!==JSON.stringify(report.rows))throw Error('early rows differ');
  console.log(JSON.stringify(s,null,2));
}
