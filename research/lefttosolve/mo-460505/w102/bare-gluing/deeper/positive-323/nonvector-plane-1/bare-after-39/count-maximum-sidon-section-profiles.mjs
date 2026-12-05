import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
export function smallSidonProfiles() {
 const V=Array.from({length:27},(_,n)=>[n%3,Math.floor(n/3)%3,Math.floor(n/9)]),add=(x,y)=>V[x].reduce((a,b,i)=>a+((b+V[y][i])%3)*3**i,0);
 function mul(x,y){const p=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=V[x][i]*V[y][j];for(const i of [4,3]){p[i-2]+=p[i];p[i-3]+=p[i];}return p[0]%3+3*(p[1]%3)+9*(p[2]%3);}
 const pow=(x,k)=>{let s=1;for(let i=0;i<k;i++)s=mul(s,x);return s;},out=[];
 const inv=Array.from({length:27},(_,i)=>i?pow(i,25):null);
 for(const k of [2,4]){const fs=[];for(const a of [0,1])for(let b=0;b<(a?27:2);b++){const f=V.map((_,x)=>add(pow(x,k),add(mul(a,pow(x,k===2?3:1)),mul(b,pow(x,9))))),hist=Array(7).fill(0),ns=Array(27).fill(0);for(const y of f)ns[y]++;for(const n of ns)hist[n]++;fs.push({a,b,three:ns.filter(n=>n===3).length,hist:hist.slice(0,1+Math.max(...ns)),fibres_three:Array.from({length:27},(_,y)=>V.map((_,x)=>x).filter(x=>f[x]===y)).filter(xs=>xs.length===3)});}out.push({k,representatives:fs});}
 return out;
}
export function sidonSectionCounts(){
 const pow=[1,3,9,27,81,243],v=Array.from({length:729},(_,i)=>pow.map(p=>Math.floor(i/p)%3)),add=new Int16Array(729**2),neg=new Int16Array(729);for(let i=0;i<729;i++)for(let j=0;j<729;j++)add[i*729+j]=((i+j)%3)+3*add[Math.floor(i/3)*729+Math.floor(j/3)];for(let i=0;i<729;i++)neg[i]=add[729*i+i];const sum=(x,y)=>add[729*x+y];
 const mul=(x,y)=>{const p=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=v[x][i]*v[y][j];for(const i of [4,3]){p[i-2]+=p[i];p[i-3]+=p[i];}return p[0]%3+3*(p[1]%3)+9*(p[2]%3);};
 const G=Array.from({length:2},(_,k)=>Array.from({length:27},(_,x)=>{const y=mul(x,x);return x+27*(k===0?y:mul(y,y));})),sets=G.map(a=>new Set(a)),all={};
 for(let d=2;d<=4;d++){
  const h=[{},{}],rows=[];
  function piv(p){if(p.length<d){for(let j=p.length?p[p.length-1]+1:0;j<=6-(d-p.length);j++)piv([...p,j]);return;}
   const b=p.map(j=>pow[j]),free=[];for(let i=0;i<d;i++)for(let j=p[i]+1;j<6;j++)if(!p.includes(j))free.push([i,pow[j]]);
   function vals(i){if(i<free.length){const [k,x]=free[i];vals(i+1);b[k]+=x;vals(i+1);b[k]+=x;vals(i+1);b[k]-=2*x;return;}
    const H=[0];for(const x of b){const l=H.length;for(const t of [x,neg[x]])for(let j=0;j<l;j++)H.push(sum(t,H[j]));}const membership=new Int16Array(729).fill(-1);let cls=0;for(const k of G.flat())if(membership[k]<0){for(const x of H)membership[sum(x,k)]=cls;cls++;}
    const profiles=[];for(let idx=0;idx<2;idx++){const a=new Uint8Array(Math.round(729/H.length));for(const x of G[idx])a[membership[x]]++;const hist=Array(28).fill(0);for(const z of a)hist[z]++;const key=hist.slice(0,1+Math.max(...a)).join(',');h[idx][key]=(h[idx][key]||0)+1;profiles.push(key);}if(profiles[0]!==profiles[1]&&rows.length<4)rows.push([b.slice(),profiles]);
   }vals(0);
  }piv([]);all[d]={square:h[0],fourth:h[1],number:[...Object.values(h[0])].reduce((a,b)=>a+b,0),profile_count:[Object.keys(h[0]).length,Object.keys(h[1]).length],distinguishing:[...new Set([...Object.keys(h[0]),...Object.keys(h[1])])].filter(k=>h[0][k]!==h[1][k]).map(k=>[k,h[0][k]||0,h[1][k]||0])};
 }
 return all;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [out]=process.argv.slice(2);if(!out)throw Error('Expected OUTPUT');writeFileSync(out,JSON.stringify({normalized:smallSidonProfiles(),all_affine_sections:sidonSectionCounts()})+'\n');}
