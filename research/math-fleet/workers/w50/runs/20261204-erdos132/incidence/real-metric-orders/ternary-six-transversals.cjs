const {rationalPlace}=require("./ternary-third-five.cjs");
function f9Joint(word,n,allowed){
 const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
 const neg=a=>(3-a%3)%3+3*((3-Math.floor(a/3))%3);
 const sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>((a%3*(b%3)+2*Math.floor(a/3)*Math.floor(b/3))%3)+3*((a%3*Math.floor(b/3)+Math.floor(a/3)*(b%3))%3);
 const subtab=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>sub(i,j)));
 const multab=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>mul(i,j)));
 const coset=a=>a%3===0||a<3?1:2;
 let w=Array.from({length:n},()=>Array(n).fill(-1));let t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=Number(word[t++]);
 const count=Array(10).fill(0);for(const v of word)count[Number(v)]++;
 let order=[],left=Array.from({length:n},(_,i)=>i),seen=new Set;
 while(left.length){const s=i=>order.reduce((k,j)=>k+(seen.has(w[i][j])?100:0)+count[w[i][j]],0);
 left.sort((i,j)=>s(j)-s(i));const a=left.shift();for(const j of order)seen.add(w[a][j]);order.push(a)}
 const pos=[0,1],im=[0,1],initial=Array(10).fill(0);initial[w[order[0]][order[1]]]=2+1;
 function test(ux,uy,labels){
  const r=pos.length;if(r===n)return {order,x:[...pos],y:[...im],labels};
  for(let x=0;x<9;x++){if(ux>>x&1)continue;for(let y=0;y<9;y++){if(uy>>y&1)continue;
    const lab=labels.slice();let ok=true;
    for(let j=0;j<r;j++){const dx=subtab[x][pos[j]],dy=subtab[y][im[j]],col=w[order[r]][order[j]];
     const z=2*multab[dx][dy]+(coset(dx)-1)+1;
     if(lab[col]&&lab[col]!==z){ok=false;break}
     if(!lab[col])for(let q=0;q<lab.length;q++)if(lab[q]&&!allowed[col][q].some(t=>multab[t][Math.floor((lab[q]-1)/2)]===multab[dx][dy])){ok=false;break}
     if(!ok)break;lab[col]=z;}
    if(!ok)continue;pos.push(x);im.push(y);const s=test(ux|1<<x,uy|1<<y,lab);if(s)return s;pos.pop();im.pop();
  }}return null;
 }
 return test(3,3,initial);
}
function allowedF9(row){
 const place=rationalPlace(row.f),h=row.lengths.length;
 const mul=(a,b)=>(a%3*(b%3)+2*Math.floor(a/3)*Math.floor(b/3))%3+3*((a%3*Math.floor(b/3)+Math.floor(a/3)*(b%3))%3);
 const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
 function red(c){
   let [n,d]=c.split('/').map(BigInt);if(n===0n)return {v:Infinity,t:0};
   let v=0;while(n%3n===0n){n/=3n;v++}while(d%3n===0n){d/=3n;v--}
   return {v,t:Number(((n*d)%3n+3n)%3n)};
 }
 const rr=[];for(let i=0;i<h;i++){rr[i]=[];for(let j=0;j<h;j++){
  const poly=place.polynomial(place.normed(row.lengths[i],row.lengths[j],1)).map(red);
  const min=Math.min(...poly.map(c=>c.v)),co=poly.map(c=>c.v===min?c.t:0),roots=[];
  for(let x=1;x<9;x++)if(co.reduce((z,v)=>add(mul(z,x),v),0)===0)roots.push(x);
  rr[i][j]=roots;
 }}
 return rr;
}
function replacements(row,word,n){
 const field=rationalPlace(row.f),{read,zero,prod,quotient,addV:add,subV:sub,scale,key}=field;
 const old=row.lengths.map(read),keys=new Set(old.map(key)),z=zero(),iszero=x=>key(x)===key(z);
 let w=Array.from({length:n},()=>Array(n).fill(z)),t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=old[word[t++]];
 const positions=new Map();const line=[];
 for(let skipped=0;skipped<n;skipped++){
  const sites=Array.from({length:n},(_,i)=>i).filter(i=>i!==skipped),o=sites[0];let b,c,B,C,M,det=z;
  outer:for(const u of sites)for(const v of sites){if(u===o||u>=v||v===o)continue;
    b=u;c=v;B=w[o][b];C=w[o][c];M=sub(add(B,C),w[b][c]);det=sub(scale(prod(B,C),4),prod(M,M));if(!iszero(det))break outer;
  }
  if(iszero(det)){line.push(skipped);continue;}
  const oldSites=w[o].map((d,i)=>({d,l:sub(add(B,d),w[b][i]),m:sub(add(C,d),w[c][i])}));
  for(const d of old)for(const e of old)for(const f of old){
   const l=sub(add(B,d),e),m=sub(add(C,d),f);
   const x=quotient(sub(scale(prod(C,l),2),prod(M,m)),det);
   const y=quotient(sub(scale(prod(B,m),2),prod(M,l)),det);
   if(!iszero(sub(scale(d,2),add(prod(x,l),prod(y,m)))))continue;
   const ds=oldSites.map(v=>sub(add(d,v.d),add(prod(x,v.l),prod(y,v.m))));
   if(ds.some(iszero)||sites.some(i=>!keys.has(key(ds[i]))))continue;
   const dup=!keys.has(key(ds[skipped]));if(dup&&old.some(q=>field.integralAt(quotient(q,ds[skipped]),3)))continue;
   positions.set(ds.map(key).join(';'),{kid:dup?skipped:n,inner:dup?key(ds[skipped]):null,distances:ds.map(key)});
  }
 }
 const cc=Array(n+1).fill(0);for(const v of positions.values())cc[v.kid]++;
 return {line,cc,capacity:n+cc.reduce((a,x,i)=>a+Math.min(x,i===n?(n===9?0:4):3),0),positions:[...positions.values()]};
}
function tiles(row,word,data,n){
 const F=rationalPlace(row.f),{read,zero,prod,quotient,addV:add,subV:sub,scale,key}=F;
 const old=row.lengths.map(read),keys=new Set(old.map(key)),zeroKey=key(zero()),fromKey=s=>read(row.f?s.split(':'):s);
 const w=Array.from({length:n},()=>Array(n).fill(zero()));let t=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=old[word[t++]];
 let b,c,B,C,M,det=zero();outer:for(b=1;b<n;b++)for(c=b+1;c<n;c++){
   B=w[0][b];C=w[0][c];M=sub(add(B,C),w[b][c]);det=sub(scale(prod(B,C),4),prod(M,M));if(key(det)!==zeroKey)break outer}
 if(key(det)===zeroKey)throw Error('degenerate');
 const P=data.positions.filter(s=>s.kid<9).map(s=>{
   const ds=s.distances.map(fromKey),d=ds[0],l=sub(add(B,d),ds[b]),m=sub(add(C,d),ds[c]);
   const x=quotient(sub(scale(prod(C,l),2),prod(M,m)),det),y=quotient(sub(scale(prod(B,m),2),prod(M,l)),det);
   return {...s,d,l,m,x,y};
 });
 const distances=P.map((u,i)=>P.map((v,j)=>key(sub(add(u.d,v.d),add(prod(u.x,v.l),prod(u.y,v.m))))));
 const params=new Map();for(const u of P)if(u.inner){let q=fromKey(u.inner);params.set(key(q),q);q=scale(q,1,3);params.set(key(q),q)}
 let rich=0,maxSites=n,maxSurplus=-999;
 for(const d of params.values()){
   const inner=new Set([key(d),key(scale(d,3))]);if([...inner].some(x=>keys.has(x)))continue;
   const ids=P.map((_,i)=>i).filter(i=>!P[i].inner||inner.has(P[i].inner));
   const sizes=Array.from({length:9},(_,i)=>i<n?1:0);
   function scan(rest,count,I){
    maxSites=Math.max(maxSites,count);
    const surplus=count*(count-1)/2-I-6*count;maxSurplus=Math.max(maxSurplus,surplus);
    if(surplus>0)rich++;
    for(let j=0;j<rest.length;j++){
      const a=rest[j],k=P[a].kid,s=sizes[k];if(s>=4)continue;
      const next=rest.slice(j+1).filter(b=>(P[b].kid===k?inner:keys).has(distances[a][b]));
      sizes[k]++;scan(next,count+1,I+s);sizes[k]--;
    }
   }
   scan(ids,n,0);
 }
 return {id:data.id,solution:data.sol,parameters:params.size,maxSites,maxSurplus,rich};
}
function replacementProfiles(words,n,K,vertices){
 const matrices=new Map();for(const id of vertices){let t=0;const w=Array.from({length:n},()=>Array(n).fill(-1));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=words[id][t++];matrices.set(id,w)}
 const result=[];
 for(const [id,A] of matrices){
  const rows=[];
  for(let skip=0;skip<n;skip++){
   const ia=Array.from({length:n},(_,i)=>i).filter(i=>i!==skip),allowed=new Set();
   for(const [id2,B] of matrices)for(let bskip=0;bskip<n;bskip++){
    const ib=Array.from({length:n},(_,i)=>i).filter(i=>i!==bskip),h=Math.max(...words[id2])+1;
    const matches=[];
    function iso(map,used,labels,taken){
     const i=map.length;
     if(i===ia.length){
       const unresolved=Array.from({length:h},(_,i)=>i).filter(i=>labels[i]===-1);
       function complete(r,present){
         if(r===unresolved.length){allowed.add(map.map(v=>labels[B[bskip][v]]).join(''));return}
         const q=unresolved[r];for(let j=0;j<K;j++)if(!(present>>j&1)){labels[q]=j;complete(r+1,present|1<<j)}labels[q]=-1;
       }
       complete(0,taken);return;
     }
     for(const b of ib){if(used>>b&1)continue;const labels2=labels.slice();let tk=taken,ok=true;
       for(let j=0;j<i;j++){const u=B[b][map[j]],v=A[ia[i]][ia[j]];if(labels2[u]!==-1){if(labels2[u]!==v){ok=false;break}}else{if(tk>>v&1){ok=false;break}tk|=1<<v;labels2[u]=v}}
       if(ok)iso([...map,b],used|1<<b,labels2,tk);
     }
    }
    iso([],0,Array(h).fill(-1),0);
   }
   const own=ia.map(i=>A[skip][i]).join('');if(!allowed.has(own))throw Error('original missing');
   rows.push({id:skip,own,alternatives:[...allowed].filter(s=>s!==own)});
  }
  result.push({id,rows,upper:rows.reduce((t,r)=>t+Math.min(4,1+r.alternatives.length),0)});
 }
 return result;
}
function transversalCensus(patterns,solutions) {
 const {patterns:words,n}=patterns;
 if(n!==8&&n!==9)throw Error("requires eight or nine sites");
 const candidates=[],loose=new Set();
 let flexible=0,rigid=0,placements=0,admissible=0;
 const unrestricted=Array.from({length:6},()=>Array.from({length:6},()=>[1,2,3,4,5,6,7,8]));
 for(let id=0;id<words.length;id++){
  const word=words[id],h=Math.max(...word)+1,model=solutions.by_pattern[id];
  if(!f9Joint(word,n,unrestricted))continue;
  if(model.flexible){loose.add(id);flexible++;continue;}
  for(const [sol,row] of model.solutions.entries()){
   const ratio=allowedF9(row);
   if(ratio.flat().some(v=>!v.length)||!f9Joint(word,n,ratio))continue;
   admissible++;if(h<6){loose.add(id);continue}
   rigid++;
   const data={id,sol,...replacements(row,word,n)};
   if(data.line.length)throw Error("unresolved collinear anchor");
   const proof={id,sol,capacity:data.capacity};
   if(data.capacity>=14){placements++;proof.search=tiles(row,word,data,n);if(proof.search.rich!==0)throw Error("strictly rich extension");}
   candidates.push(proof);
  }
 }
 const remaining=[...loose].sort((a,b)=>a-b);
 const columns=replacementProfiles(words,n,6,remaining);
 if(n===9&&(admissible!==27||rigid!==25||flexible!==2||placements!==6||remaining.join(",")!=="84,123,124,520"||columns.some(r=>r.upper>=14)))throw Error("unexpected nine-site result");
 return {n,patterns:words.length,admissible,rigid,flexible,placements,remaining,columns:columns.map(r=>({id:r.id,upper:r.upper,alternativeCounts:r.rows.map(x=>x.alternatives.length)})),candidates};
}
if(require.main===module){
 const fs=require("node:fs");const [a,b]=process.argv.slice(2);const read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
 process.stdout.write(JSON.stringify(transversalCensus(read(a),read(b)),null,2)+"\n");
}

module.exports={replacementProfiles,allowedF9,f9Joint};
