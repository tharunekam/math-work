export function auditQuadrangles() {
 const N=27,vec=x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)];
 const enc=x=>x[0]+3*x[1]+9*x[2],add=(x,y)=>enc(vec(x).map((v,i)=>(v+vec(y)[i])%3)),neg=x=>add(x,x),rep=x=>Math.min(x,neg(x));
 const points=Array.from({length:N-1},(_,i)=>i+1).filter(i=>rep(i)===i),lineMap=new Map();
 for(const a of points)for(const b of points)if(a<b){const line=[a,b,rep(add(a,b)),rep(add(a,neg(b)))].sort((x,y)=>x-y);lineMap.set(line.join(','),line);}
 const lines=[...lineMap.values()];
 function gram(list){const G=Array(9).fill(0);for(const p of list){const v=vec(p);for(let i=0;i<3;i++)for(let j=0;j<3;j++)G[3*i+j]=(G[3*i+j]+v[i]*v[j])%3;}return G.join('');}
 let quadrangles=0,orientations=0;const profile={},wanted='0,2,2/1,0,3/2,1,1';let standard;
 for(let l=3;l<points.length;l++)for(let k=2;k<l;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
  const Q=[points[i],points[j],points[k],points[l]],size=L=>L.filter(d=>Q.includes(d)).length;
  if(lines.some(L=>size(L)>2))continue;quadrangles++;
  const secants=lines.filter(L=>size(L)===2),external=lines.filter(L=>size(L)===0);
  const diagonal=points.filter(d=>!Q.includes(d)&&secants.filter(L=>L.includes(d)).length===2),ordinary=points.filter(d=>!Q.includes(d)&&!diagonal.includes(d));
  if(diagonal.length!==3||ordinary.length!==6||external.length!==3||external.some(L=>L.filter(d=>diagonal.includes(d)).length!==2))throw Error('quadrangle or external triangle');
  if(gram(Q)!==gram(diagonal)||gram(Q)!==gram(ordinary)||gram(points)!=='000000000')throw Error('ternary Gram relation');
  const hist=new Map;for(const L of lines){const key=[size(L),L.filter(d=>diagonal.includes(d)).length,L.filter(d=>ordinary.includes(d)).length].join(',');hist.set(key,(hist.get(key)||0)+1);}
  if([...hist.keys()].sort().join('/')!==wanted||hist.get('0,2,2')!==3||hist.get('1,0,3')!==4||hist.get('2,1,1')!==6)throw Error('wrong local cut types');
  let count=0;for(const u of external[0])for(const v of external[1])for(const w of external[2]){
   const omitted=[u,v,w],used=external.flatMap((L,i)=>L.filter(x=>x!==omitted[i]));if(new Set(used).size!==9)continue;
   if([...omitted].sort((x,y)=>x-y).join(',')!==diagonal.join(','))throw Error('holes differ from diagonal points');count++;
  }
  if(count!==2)throw Error('external triangle orientations');orientations+=count;
  for(const [t,n]of hist)profile[t]=(profile[t]||0)+n;
  if(Q.join(',')==='1,3,9,13')standard={short:Q,total:diagonal,ordinary,external,normal_gram:gram(Q)};
 }
 if(quadrangles!==234||orientations!==468||!standard)throw Error('incomplete census');
 return {local_projective_points:points.length,local_projective_lines:lines.length,all_short_quadrangles:quadrangles,external_triangle_orientations:orientations,signed_host_tables:8*orientations,all_quad_line_intersections:profile,standard};
}

if(process.argv[1] && import.meta.url.endsWith("/"+process.argv[1].split("/").at(-1))) console.log(JSON.stringify(auditQuadrangles()));
