"use strict";
function coreTools(){
 const bit=i=>1n<<BigInt(i),full=n=>bit(n)-1n;
 function idx(x){if(x<=0xffffffffn)return 31-Math.clz32(Number(x));return 63-Math.clz32(Number(x>>32n));}
 function bits(m){let a=[];while(m){let b=m&-m;a.push(idx(b));m^=b;}return a}
 const pop=m=>bits(m).length,sub=(a,b)=>(a&b)===a;
 function graph(d){
  let K=3*d-1,N=K+8,G=Array(N).fill(0n);
  function edge(x,y){G[x]|=bit(y);G[y]|=bit(x)}
  for(let y=0;y<K;y++){for(let x=0;x<y;x++)if(y%3===(x+1)%3)edge(x,y);for(let j=y%3;j<6;j+=3)edge(y,K+j)}
  for(let j=0;j<6;j++){edge(K+j,K+(j+1)%6);edge(K+j,K+6+j%2)}
  edge(K+6,K+7);return G
 }
 function attr(d,k,e){
  let K=3*d-1,G=graph(d),S=full(G.length),I=BigInt(e)<<BigInt(K);for(let j=k;j<K;j+=3)I|=bit(j);
  let outside=bits(S^I),M=outside.map(i=>G[i]&I),ps=[...new Set(M)],mn=ps.filter(p=>!ps.some(q=>q!==p&&sub(q,p)));
  let eligible=new Set;
  const key=p=>p<(I^p)?p:I^p;
  for(const p of ps){if(Math.min(pop(p),pop(I^p))<2)continue;
   let paired=mn.some((x,h)=>mn.slice(h+1).some(y=>!(x&y)&&(sub(x|y,p)||sub(x|y,I^p))));
   if(!paired)eligible.add(key(p));
  }
  let pairs=[...new Set(ps.filter(p=>Math.min(pop(p),pop(I^p))>=2).map(key))].sort((a,b)=>a<b?-1:1);
  let fixed=new Map(ps.filter(p=>Math.min(pop(p),pop(I^p))<2).map(p=>[p,pop(p)<=1?-1:1]));
  return {K,G,S,I,ps,pairs,fixed,eligible,outside}
 }
 function templates(rep=true){
  let t=[];
  for(let d=3;d<=12;d++)for(let [phase,e]of(rep?[[0,98],[2,74]]:[[0,98],[0,148],[1,104],[1,133],[2,74],[2,145]])){
   let {K,G,S,I,ps,pairs,fixed,eligible,outside}=attr(d,phase,e),map=fixed;
   let middle=0n;for(let i=1;i<d-2;i++)middle|=7n<<BigInt(3*i);
   for(const z of ps)for(const h of[z,I^z])if(pop(h)===1&&(h&middle))throw Error('pooled singleton');
   function fits(p,c){for(let[q,v]of map){if(q===p)continue;if(sub(p,q)&&(v<c||v===0&&c===0)||sub(q,p)&&(v>c||v===0&&c===0))return false}return true}
   function dfs(k,tied){
    if(k<pairs.length){let p=pairs[k];for(let c of[-1,0,1]){
     if(!c&&!eligible.has(p)||!fits(p,c)||!fits(I^p,-c))continue;
     map.set(p,c);map.set(I^p,-c);dfs(k+1,tied||!c);map.delete(p);map.delete(I^p);
    }return}
    if(!tied)return;let tags=G.map((g,j)=>I&bit(j)?'i':['l','t','h'][map.get(g&I)+1]).join('');
    if(!tags.includes('t'))return;
    let groups=[],pool=[];for(let i=0;i<d-1;i++){let c=tags.slice(3*i,3*i+3);if(groups.length&&groups.at(-1)[0]===c)groups.at(-1)[1]++;else groups.push([c,1,i]);}
    if(groups.some(([c,h])=>h>3||(h>1&&c.includes('t')))||groups.filter(([c])=>!c.includes('t')).length>3||groups.filter(([c])=>c.includes('t')).length>2)return;
    for(let[c,h,i]of groups)if(h===3)pool.push(i+1);
    t.push({d,phase,e,tags,pool,key:d+'-'+e+'-'+tags+'-'+pool.join('.')});
   }
   dfs(0,false)
  }return t
 }
 function maximal(G,S){
  const H=G.map((g,i)=>S&~(g|bit(i))),ans=[];
  function go(P,R,X){
   if(!P){if(!X)ans.push(R);return}
   let best=-1,m=-1;for(let i of bits(P|X)){const k=pop(P&H[i]);if(k>m){m=k;best=i;}}
   for(let i of bits(P&~H[best])){let b=bit(i);go(P&H[i],R|b,X&H[i]);P^=b;X|=b}
  }
  go(S,0n,0n);return ans.sort((a,b)=>a<b?-1:1)
 }
 function constraints(t){
  let {d,phase,e,tags,pool}=t,{K,G,S,I}=attr(d,phase,e),out=bits(S^I),A=G.slice(),lo=0n,ti=0n,inside=0n;
  for(let i of out){if(tags[i]==='l')lo|=bit(i);if(tags[i]==='t')ti|=bit(i)}
  for(let k of pool){let i=3*k;A[i]|=bit(i+2);A[i+2]|=bit(i);inside|=7n<<BigInt(i)}
  if(ti&inside)throw Error('pooled tie');
  let r=[[0n,0,0,0]];
  for(let i of bits(S)){r.push([bit(i),-1,0,1]);if(!(bit(i)&inside))r.push([bit(i),1,2,1])}
  for(let M of maximal(A,S))r.push([M,1,4,0]);r.push([I,1,4,0],[I,-1,-4,0]);
  for(let j of out){let M=G[j]&I;r.push([M,-1,-1,1]);if(tags[j]==='h')r.push([M,-1,-2,1]);else if(tags[j]==='l')r.push([M,1,2,1]);else if(tags[j]==='t')r.push([M,1,2,0],[M,-1,-2,0]);else throw Error('tag')}
  for(let q of maximal(A,ti|lo))if(q&lo)r.push([q,1,1,1]);
  let trials=bits(I).filter(j=>G[j]&ti).map(j=>[j,[G[j]&ti,-1,-1,0]]);
  return [G.length,r,trials]
 }
 function columns(n,r){return r.map(([m,k,b,s])=>[...Array.from({length:n},(_,i)=>b-10*k*Number((m>>BigInt(i))&1n)),s])}
 function construct(phase,n,rows){
  let cols=columns(n,rows),w=phase(cols,n+1);if(!w)return null;
  for(let den=1;den<=1000;den++){let v=w.map(([j,x])=>[j,Math.round(x*den)]).filter(([j,u])=>u>0);
   if(v.length&&Array.from({length:n},(_,i)=>v.reduce((a,[j,k])=>a+cols[j][i]*k,0)).every(z=>z===0)&&v.reduce((a,[j,k])=>a+cols[j][n]*k,0)>0)return v;
  }throw Error('numerical Farkas candidate failed exact integer replay')
 }
 return {graph,attr,templates,constraints,columns,construct,bits}
}
module.exports=coreTools;
