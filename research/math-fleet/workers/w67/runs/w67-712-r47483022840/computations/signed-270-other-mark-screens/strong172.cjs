const pc=Array.from({length:16},(_,z)=>z.toString(2).replace(/0/g,"").length);
function strongTable(P,L,eng,markedMask,kept){const O=eng.O,root=P[0],tag=L[P[0]],agree=k=>!kept||kept.some(([j,r])=>j===k[0]&&r===k[1]),approve=O[root].map((rs,j)=>rs.filter((v,k)=>agree([j,v.rawIndex??k])));const cached=new Map,arc=(i,j,w)=>i===0?L[P[j]].inc[0]:i>=11?(w>>(i-11))&1:-1;
function matches(v,i,j,a,b){const ab=arc(i,j,b),ba=arc(j,i,a);return (ab<0||ab===v.ab)&&(ba<0||ba===v.ba)&&v.cm[2]===pc[a&b]&&v.cm[0]===L[P[i]].inc[0]*L[P[j]].inc[0];}
const rootChoices=Array.from({length:15},(_,i)=>Array.from({length:16},(_,m)=>i===0?[]:approve[P[i]].filter(v=>matches(v,0,i,markedMask,m))));function get(i,j,a,b){const key=((i*15+j)*16+a)*16+b;if(cached.has(key))return cached.get(key);
const rs=i===0?rootChoices[j][b]:j===0?rootChoices[i][a].map(v=>({...v,ab:v.ba,ba:v.ab})):O[P[i]][P[j]].filter(v=>matches(v,i,j,a,b)&&rootChoices[i][a].some(A=>rootChoices[j][b].some(B=>eng.tri(root,P[i],P[j],A,B,v))));const d=L[P[i]].d,J5=j>=1&&j<=10;
let l=rs.map(v=>[J5?v.ba:0,v.ab,v.cm[1],v.h,2*v.ab*v.h+(!v.ab&&!v.ba?Math.max(0,v.h-Math.floor((d-1)/2)):0)]);cached.set(key,l);return l;}return get;}
function canonicalHigh(P,M){let perm=[];function go(){if(perm.length<4){for(let k=0;k<4;k++)if(!perm.includes(k)&&P[11+k]===P[11+perm.length]){perm.push(k);if(!go())return false;perm.pop();}return true;}let mask=z=>perm.reduce((v,p,i)=>v+(((z>>p)&1)<<i),0),V=M.slice(0,11).map(mask);for(let a=1;a<11;){let b=a+1;while(b<11&&P[b]===P[a])b++;V.splice(a,b-a,...V.slice(a,b).sort((u,v)=>u-v));a=b;}V.push(...perm.map(k=>mask(M[11+k])));for(let j=0;j<15;j++)if(V[j]!==M[j])return V[j]>M[j];return true;}return go();}

module.exports={strongTable,canonicalHigh};
