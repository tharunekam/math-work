function catalog(r){let out=[];function go(v,p,n){if(v.length===r){if(v.at(-1)<=0)return;let signed=false,tail=0;for(let i=r-1;i>=0;i--){tail+=v[i];if(tail<0)signed=true;}if(p===3&&!signed)return;out.push({v,neg:3-n,pos:3-p});return;}for(let c=-3;c<=3;c++){if(!c)continue;let P=p+Math.max(0,c),N=n+Math.max(0,-c);if(P<=3&&N<=3)go([...v,c],P,N);}}go([],0,0);return out;}
function allSums(a,b){const out=new Set();for(const x of a)for(const y of b)out.add(x+y);return out;}
let state=0xd837acf1;
function rnd(cap){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%cap;}
function witness(pattern,r) {
  const {v,neg,pos}=pattern,k=v.at(-1);
  let m=0;while(m<r&&v.slice(m).reduce((a,b)=>a+b,0)>=0)m++;
  for(let tries=0;tries<10000;tries++) {
    const base=1e5+rnd(10000),A=[],B=[];
    for(let i=0;i<pos;i++)A.push(1+rnd(700));
    for(let i=0;i<neg;i++)A.push(base-1000+rnd(700));
    if(!A.length)A.push(1+rnd(700));
    if(new Set(A).size!==A.length)continue;
    let current=base;
    for(let i=0;i<r;i++){current+=10+rnd(400);if(pos===0&&i===m)current+=10*base;B.push(current);}
    const value=v.reduce((s,c,i)=>s+c*B[i],0)+A.slice(0,pos).reduce((s,a)=>s+a,0)-A.slice(pos,pos+neg).reduce((s,a)=>s+a,0);
    if(value>=0)continue;
    const old=A.map(x=>k*x),news=B.map(x=>k*x);news[r-1]-=value;
    const full=[...old,...news],lookup=new Map(),collisions=[];
    for(let i=0;i<full.length;i++)for(let j=0;j<=i;j++)for(let l=0;l<=j;l++){
      const ids=[l,j,i],sum=full[l]+full[j]+full[i];
      if(lookup.has(sum))collisions.push([lookup.get(sum),ids]);else lookup.set(sum,ids);
    }
    if(collisions.length!==1)continue;
    const [a,b]=collisions[0],index=old.length,vec=news.map((_,i)=>a.filter(z=>z===index+i).length-b.filter(z=>z===index+i).length);
    if(vec.at(-1)<0)for(let i=0;i<vec.length;i++)vec[i]=-vec[i];
    if(vec.some((c,i)=>c!==v[i]))continue;
    return {coefficients:v,positiveOldSlots:pos,negativeOldSlots:neg,old:old.sort((a,b)=>a-b),fresh:news,collision:[a.map(i=>full[i]),b.map(i=>full[i])]};
  }
  throw Error('witness search failed '+v);
}
const result={};
for(let r=2;r<=6;r++)result[r]=catalog(r).map(c=>witness(c,r));
console.log(JSON.stringify(result,null,2));
