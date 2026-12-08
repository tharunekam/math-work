import {F,A,S,M,sg} from './profile-arithmetic.mjs';
const palettes=[[F(1,0,4),F(3,0,4),F(7,0,4)], [F(2,-1,2),F(1,0,2),F(2,1,2)]];
const profiles=Array.from({length:27},(_,k)=>[Math.floor(k/9),Math.floor(k/3)%3,k%3]);
function graph(shape,pal) {
  const [r,s,h]=shape,g=r+s-h,D=4*r*s-g*g;
  const form=(u,v)=>A(S(M(s,M(u,u)),M(g,M(u,v))),M(r,M(v,v)));
  const U=profiles.map(([i,j,k])=>S(A(pal[i],r),pal[j]));
  const V=profiles.map(([i,j,k])=>S(A(pal[i],s),pal[k]));
  const take=Array.from({length:27},(_,k)=>k).filter(k=>sg(S(form(U[k],V[k]),M(D,pal[profiles[k][0]])))===0);
  const all=[...pal,1,3];const edges=new Map();
  for(const k of take)for(const l of take) {
    const d=form(S(U[k],U[l]),S(V[k],V[l]));
    edges.set(27*k+l,all.findIndex(z=>!sg(S(d,M(D,z)))));
  }
  let biggest=0,count={},hists={};function clique(W,rem){biggest=Math.max(biggest,W.length);if(W.length===6){
    const freq=[0,0,0,0,0];for(const side of shape)freq[side===1?3:4]++;
    for(let b=0;b<6;b++){for(const val of profiles[W[b]])freq[val]++;for(let a=0;a<b;a++)freq[edges.get(27*W[a]+W[b])]++}
    hists[freq]=(hists[freq]||0)+1;}count[W.length]=(count[W.length]||0)+1;
    for(let i=0;i<rem.length;i++){const v=rem[i];clique([...W,v],rem.slice(i+1).filter(t=>edges.get(v*27+t)>=0));}}
  clique([],take);
  const miss=[];for(let i=0;i<take.length;i++)for(let j=0;j<i;j++)if(edges.get(27*take[i]+take[j])<0)miss.push([take[j],take[i]]);
  return {shape,pool:take,biggest,count,miss,hists};
}
const profilesByFrame=[[1,1,1],[1,1,3],[3,3,1]].flatMap(shape=>palettes.map(p=>graph(shape,p)));
console.log(JSON.stringify(profilesByFrame,null,2));