'use strict';
const fs=require('node:fs'),z=require('node:zlib'),path=require('node:path'),vm=require('node:vm');
function smallOracle(n,check) {
  const triples=[],pairs=[],quads=[],lookup=new Map();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) {
    pairs.push([i,j]);
    for(let k=j+1;k<n;k++){lookup.set([i,j,k].join(','),triples.length);triples.push([i,j,k]);}
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){
    let max=0;for(const t of [[i,j,k],[i,j,l],[i,k,l],[j,k,l]])max|=1<<lookup.get(t.join(','));quads.push(max);
  }
  const best=new Int8Array(1<<triples.length).fill(-1),out=Array(n).fill(0);
  function enumerate(p,arcs){
    if(p<pairs.length){const [a,b]=pairs[p];
      enumerate(p+1,arcs);out[a]|=1<<b;enumerate(p+1,arcs+1);out[a]^=1<<b;
      out[b]|=1<<a;enumerate(p+1,arcs+1);out[b]^=1<<a;return;
    }
    let allowed=0;triples.forEach(([a,b,c],k)=>{
      if(!((out[a]>>b&1)&&(out[a]>>c&1))&&!((out[b]>>a&1)&&(out[b]>>c&1))&&!((out[c]>>a&1)&&(out[c]>>b&1)))allowed|=1<<k;
    });
    let r=allowed;for(;;){if(arcs>best[r])best[r]=arcs;if(!r)break;r=(r-1)&allowed;}
  }
  enumerate(0,0);let examined=0;
  for(let h=0;h<best.length;h++){
    if(quads.some(q=>(h&q)===q))continue;
    const word=triples.map((_,i)=>String(h>>i&1)).join(''),E=word.split('1').length-1;
    let a=check(n,E,word,0,true);
    if(a.maximum!==best[h])throw Error('oracle mismatch '+n+'/'+word+': '+a.maximum+' vs '+best[h]);
    examined++;
  }
  return {n,directed_partial_orientations:3**pairs.length,ordinary_families_tested:examined};
}
function replayWitnesses(n,edges,table){
 const ts=[],bits=[];for(let c=2;c<n;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){ts.push([a,b,c]);bits.push(1n<<BigInt(bits.length));}
 const ids=Array.from({length:n},()=>Array.from({length:n},()=>new Int16Array(n).fill(-1)));
 ts.forEach(([a,b,c],k)=>{ids[a][b][c]=k;});
 let counted=0,quadChecks=0;const histogram={};
 for(const line of table.trimEnd().split('\n')){
  const [index,ord,arcs,encoded]=line.split('\t'),row=encoded.split(',').map(Number),mask=BigInt(ord),A=Number(arcs);
  if(Number(index)!==counted++||row.length!==n||row.some(v=>!Number.isSafeInteger(v)||v<0||v>=(1<<n)))throw Error('invalid row');
  const t=bits.map(b=>(mask&b)!==0n);if(mask>>BigInt(bits.length)!==0n||t.filter(x=>x).length!==edges)throw Error('ordinary count');
  let repeated=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(row[i]>>j&1){if(i===j)throw Error('loop');repeated++;}if(repeated!==A)throw Error('arc count');
  const yes=(a,b,c)=>a===c?false:a===b?!!(row[a]>>c&1):b===c?!!(row[c]>>a&1):t[ids[a][b][c]];
  for(let a=0;a<n;a++)for(let b=a;b<n;b++)for(let c=b;c<n;c++)for(let d=c;d<n;d++){
    quadChecks++;if(yes(a,b,c)&&yes(a,b,d)&&yes(a,c,d)&&yes(b,c,d))throw Error('tetrahedron in '+index+' on '+[a,b,c,d]);
  }
  histogram[A]=(histogram[A]||0)+1;
 }
 return {n,ordinary_edges:edges,verified_witnesses:counted,all_four_multisets_checked:quadChecks,histogram};
}
const root=process.argv[2]||'.',run=fs.readFileSync(path.join(root,'outgoing-csp.cjs'),'utf8');
const body=run.slice(run.indexOf('function checkFamily('),run.indexOf('const input=process.argv['));
const check=vm.runInNewContext('('+body.trim()+')');
const receipt=JSON.parse(fs.readFileSync(path.join(root,'receipt.json'),'utf8'));
const small=[2,3,4,5].map(n=>smallOracle(n,check));
const witnesses=receipt.exact.map(({vertices:n,ordinary_edges:e})=>replayWitnesses(n,e,z.gunzipSync(fs.readFileSync(path.join(root,'results','n'+n+'-e'+e+'.tsv.gz'))).toString('utf8')));
if(JSON.stringify(small)!==JSON.stringify(receipt.audited_small_instances)||JSON.stringify(witnesses)!==JSON.stringify(receipt.witness_verification))throw Error('audit comparison failed');
console.log(JSON.stringify({small,witnesses}));
