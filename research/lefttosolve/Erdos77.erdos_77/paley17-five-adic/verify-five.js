'use strict';

function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}


function searchCharts(p,finiteOnly=true,maxVisits=50000000,first=-1,input=null,cutoff=5) {
  const V=Array.from({length:input?.length??17},(_,i)=>i), sq=new Set(V.slice(1,9).map(i=>i*i%17));
  const A=input??V.map(i=>V.map(j=>Number(sq.has((i-j+17)%17))));
  const norm=z=>(z%p+p)%p, inv=Array.from({length:p},(_,x)=>x?Array.from({length:p},(_,i)=>i).find(a=>a*x%p===1):0);
  const alphabet=Array.from({length:p+1},(_,i)=>i);
  let visits=0;
  const helpers={};const models=[];
  function cutrank(M,need) {
    const n=M.length, splits=helpers[n] ||= Array.from({length:(1<<(n-1))-1},(_,k)=>k+1).map(mask=>{
      const X=[],Y=[];for(let j=0;j<n;j++)(mask>>j&1?X:Y).push(j);return [X,Y];
    }).sort((a,b)=>Math.abs(a[0].length-a[1].length)-Math.abs(b[0].length-b[1].length));
    for(const [X,Y] of splits){
      if(X.length<need||Y.length<need)continue;
      const b=X.map(i=>Y.map(j=>M[i][j]));let rank=0;
      for(let c=0;c<Y.length;c++){
        let k=rank;while(k<b.length&&!b[k][c])k++;if(k===b.length)continue;
        [b[k],b[rank]]=[b[rank],b[k]];const u=inv[b[rank][c]];
        for(let i=rank+1;i<b.length;i++){const z=b[i][c]*u%p;if(z)for(let j=c+1;j<Y.length;j++)b[i][j]=norm(b[i][j]-z*b[rank][j]);}
        if(++rank>=need)return true;
      }
    }
    return false;
  }
  const digits=V.map(()=>-1);
  function visit(M,labels,remaining) {
    if(++visits>maxVisits)throw Error("node budget exceeded");
    const n=M.length;
    if(remaining>n)return;
    if(n===0){
      const F=V.filter(i=>digits[i]!==p), B=F.map(i=>F.map(j=>i===j?digits[i]:A[i][j])),r=rk(B,p),K=r.K;
      if(K.length<cutoff)throw Error('incorrect projective lift');
      models.push(digits.slice());
      return;
    }
    if(remaining>0 && 2*(n-remaining+1)<=n && cutrank(M,n-remaining+1))return;
    const h=V.length-n,T=Array.from({length:n-1},(_,i)=>i+1),raw=M[0],neighbor=raw.findIndex(x=>x!==0);
    const sub=f=>T.map(i=>T.map(j=>i===j?0:norm(f(i,j))));
    for(const b of alphabet) {
      const orig=labels[0][b];if((finiteOnly&&orig===p)||(h===0&&first>=0&&orig!==first))continue;digits[h]=orig;
      if(b===p||neighbor<0){visit(sub((i,j)=>M[i][j]),labels.slice(1),remaining-(b===0?1:0));continue;}
      if(b!==0){
        const shift=T.map(i=>norm(raw[i]*raw[i]*inv[b]));
        const L=T.map((i,k)=>alphabet.map(z=>labels[i][z===p?p:norm(z+shift[k])]));
        visit(sub((i,j)=>M[i][j]-raw[i]*raw[j]*inv[b]),L,remaining);continue;
      }
      const u=neighbor,a=inv[raw[u]];
      const L=T.map(i=>alphabet.map(z=>{
        let old=z;
        if(i===u)old=z===p?0:z===0?p:norm(-inv[z]);
        else if(z!==p)old=norm(z+2*a*raw[i]*M[u][i]);
        return labels[i][old];
      }));
      visit(sub((i,j)=>i===u?a*raw[j]:j===u?a*raw[i]:M[i][j]-a*(raw[i]*M[u][j]+M[u][i]*raw[j])),L,remaining);
    }
  }
  visit(A,V.map(()=>alphabet.slice()),cutoff);
  return {p,finiteOnly,first,visits,candidates:models.length,models,complete:true};
}

function smallCheck(){
 const r=n=>Array.from({length:n},(_,j)=>j),p=5;let graphs=0,charts=0,thresholds=0,compared=0;
 for(let n=1;n<=4;n++){const V=r(n),pairs=V.flatMap(i=>V.slice(i+1).map(j=>[i,j]));const gs=n<=3?5**pairs.length:2**pairs.length;
   for (let g=0;g<gs;g++) {let code=g,radix=n<=3?5:2;const A=V.map(()=>V.map(()=>0));for(const [i,j] of pairs){A[i][j]=A[j][i]=code%radix;code=Math.floor(code/radix);}
    const expected=[[],[]];for(const a of r(6**n)){let z=a;const d=V.map(()=>{const i=z%6;z=Math.floor(z/6);return i;});const F=V.filter(i=>d[i]!==5),B=F.map(i=>F.map(j=>i===j?d[i]:A[i][j]));const nullity=F.length-rk(B,5).r;
      expected[0].push([d.join(''),nullity]);if(F.length===n)expected[1].push([d.join(''),nullity]);charts++;}
    for (let cut=1;cut<=n;cut++)for(const fin of [false,true]){const out=searchCharts(p,fin,100000,-1,A,cut);if(!out.complete)throw Error('incomplete');
      const exp=expected[+fin].filter(e=>e[1]>=cut).map(e=>e[0]).sort(),act=out.models.map(d=>d.join('')).sort();
      if(JSON.stringify(exp)!==JSON.stringify(act))throw Error('solution set mismatch n='+n+' g='+g+' cut='+cut);thresholds++;compared+=exp.length;}
    graphs++;
   }
 }return {graphs,charts,thresholds,qualifyingTuplesCompared:compared};
}
function run() {
 const comparison=smallCheck();
 const orders=[Array.from({length:17},(_,i)=>i),[3,7,2,10,12,16,13,4,14,11,0,15,6,8,1,9,5]];
 const sq=new Set([1,2,4,8,9,13,15,16]);
 const runs=[];
 for(const order of orders) {
  const A=order.map(i=>order.map(j=>Number(sq.has((j-i+17)%17))));
  for(const finite of [true,false]){
   const result=searchCharts(5,finite,50000000,finite?-1:5,A,5);
   if(!result.complete||result.candidates!==0)throw Error("unexpected rank at most twelve");
   runs.push({order,finiteOnly:finite,fixedFirst:finite?null:"infinity",visits:result.visits,solutions:result.candidates});
  }
 }
 return {graph:"Paley(17)",prime:5,requiredNullity:5,coveredProjectiveTuples:String(6n**17n),coveredFiniteTuples:String(5n**17n),comparison,runs};
}
if(typeof module!=="undefined" && require.main===module) console.log(JSON.stringify(run(),null,2));
