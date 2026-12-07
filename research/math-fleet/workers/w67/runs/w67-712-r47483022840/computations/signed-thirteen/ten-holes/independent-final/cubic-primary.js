function cubicGraphs(){const p=[],d=Array(6).fill(3),m=Array.from({length:6},()=>Array(6).fill(0)),out=[];let labelled=0;
 for(let i=0;i<6;i++)for(let j=0;j<i;j++)p.push([i,j]);const perms=[];function perm(a){if(a.length===6){perms.push(a.slice());return;}for(let v=0;v<6;v++)if(!a.includes(v)){a.push(v);perm(a);a.pop();}}perm([]);
 const seen=new Set();function go(k){if(k===15){if(d.some(Boolean))return;labelled++;const key=p.map(([i,j])=>m[i][j]).join("");if(seen.has(key))return;
 for(const a of perms)seen.add(p.map(([i,j])=>m[a[i]][a[j]]).join(""));out.push(p.flatMap(([i,j])=>Array.from({length:m[i][j]},()=>[i,j])));return;}
 const [i,j]=p[k];for(let z=0;z<=Math.min(d[i],d[j]);z++){m[i][j]=m[j][i]=z;d[i]-=z;d[j]-=z;go(k+1);d[i]+=z;d[j]+=z;}m[i][j]=m[j][i]=0;}
 go(0);return {labelled,out};}
function signedWitness(S){const n=13,pc=new Uint8Array(8192),union=new Uint16Array(8192),twice=new Uint16Array(8192),inside=new Uint16Array(8192);for(let m=1;m<8192;m++)pc[m]=1+pc[m&(m-1)];
 function score(k,h){let e=0;switch(k){case 3:e=h?0:1;break;case 4:e=3;break;case 5:e=7;break;case 6:e=14;break;case 7:e=h?23:22;break;case 8:e=Math.min(36,34+h);break;case 9:e=Math.min(54,48+2*h);break;case 10:e=[66,68,70,72,74,73,75][Math.min(6,h)];break;case 11:e=[89,92,94,96,98,100,100,101,101,102][Math.min(9,h)];break;case 12:e=[120,122,123,126,127,128,130,131,132,132,134,134,136][Math.min(12,h)];break;case 13:e=171;break;}return e-h;}
 for(let m=1;m<8192;m++){const b=m&-m,r=m^b,w=S[31-Math.clz32(b)];union[m]=union[r]|w;twice[m]=twice[r]|(union[r]&w);inside[m]=inside[r]|(twice[r]&w);const k=pc[m],sp=pc[m&3],forced=161-37*k+3*k*(k-1)+(k-2)*sp-9*(sp===2);const inner=pc[inside[m]],outer=10-pc[union[m]];if(forced>score(k,inner)+score(13-k,outer))return [m,k,inner,outer,forced];}
 return null;}
function covers(G){const result=[],specials=[1,1],isDisjoint=(e,f)=>!G[e].some(v=>G[f].includes(v)),all=Array.from({length:9},(_,i)=>i);
 for(const root of all){const used=[root],pairs=[];function go(left){if(left.length){const e=left[0];for(const v of left.slice(1))if(isDisjoint(e,v)){pairs.push([e,v]);go(left.filter(q=>q!==e&&q!==v));pairs.pop();}return;}
 const H=[...specials,1|(2<<root),...pairs.map(([a,b])=>(2<<a)|(2<<b)),...Array.from({length:6},(_,v)=>G.reduce((m,l,k)=>m|(l.includes(v)?2<<k:0),0))];result.push({H,proof:signedWitness(H)});}
 go(all.filter(v=>v!==root));}return result;}
module.exports={cubicGraphs,signedWitness,covers};
