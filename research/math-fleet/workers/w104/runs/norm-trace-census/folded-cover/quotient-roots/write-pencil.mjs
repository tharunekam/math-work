import fs from 'node:fs';
function foldedPencilOfS(k,a,low,C){
 const B=2**a,D=2**k,map=Array.from({length:B},()=>new Uint16Array(B));
 for(let x=0;x<B;x++)for(let y=0;y<B;y++){let r=0,z=x,t=y;while(t){if(t&1)r^=z;t>>=1;z*=2;if(z>=B)z^=B+low}map[x][y]=r}
 for(let x=1;x<B;x++)if([...map[x]].filter(v=>v===1).length!==1)throw Error('field');
 const trim=v=>{while(v.length&&!v.at(-1))v.pop();return v},add=(x,y)=>trim(Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0)^(y[i]||0)));
 const sc=(x,c)=>trim(x.map(t=>map[c][t]));
 function mul(x,y){if(!x.length||!y.length)return [];let z=Array(x.length+y.length-1).fill(0);let nz=[];for(let i=0;i<y.length;i++)if(y[i])nz.push(i);for(let i=0;i<x.length;i++)if(x[i]){let w=map[x[i]];for(let h of nz)z[h+i]^=w[y[h]]}return trim(z)}
 function sq(x){if(!x.length)return [];let z=Array(2*x.length-1).fill(0);for(let i=0;i<x.length;i++)z[2*i]=map[x[i]][x[i]];return z}
 const lam=Array(D/2+1).fill(0);for(let h=1;h<=D/2;h*=2)lam[h]=1;const s=[0,1],X=[[],[1]],V=[[],add(lam,[1])];
 function pm(x,y){let bd=mul(x[1],y[1]);return [add(mul(x[0],y[0]),sc(bd,C)),add(add(mul(x[0],y[1]),mul(x[1],y[0])),mul(lam,bd))]}
 function ps(x){let d=sq(x[1]);return [add(sq(x[0]),sc(d,C)),mul(lam,d)]}
 function pp(x,e){let r=[[1],[]];while(e){if(e%2)r=pm(r,x);e=Math.floor(e/2);if(e)x=ps(x)}return r}
 const v=pp(V,D+1),t=pm(pm(pp([s,[]],2*D),ps(X)),pp([s,V[1]],D+1));
 const norm=(x)=>add(add(sq(x[0]),mul(lam,mul(x[0],x[1]))),sc(sq(x[1]),C));
 return [norm(t),mul(lam,add(mul(v[0],t[1]),mul(v[1],t[0]))),norm(v),...v,...t]
}
const [k,a,low,C]=process.argv.slice(2,6).map(Number);const ps=foldedPencilOfS(k,a,low,C);fs.writeFileSync(process.argv[6],[`${k} ${a} ${low} ${C}`,...ps.map(v=>v.map(x=>x.toString(16).padStart(2,'0')).join('')||'00')].join('\n')+'\n');
