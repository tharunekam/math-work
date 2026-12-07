"use strict";

// Direct enumeration on the reduced short model and its generated subgroup.
const D=1147627, A=240597;
const basis=[[320268,1,179670348,1], [1059348,1,1090069092,1],
             [13771524,1,51106125564,1], [2703801,25,3297904299,125]];
const mod=(a,m)=>((a%m)+m)%m;
const key=point=>point ? point.join(",") : "O";

function field(p,which,generators,orders) {
  const inv=a=>{let i=1;while(mod(i*a,p)!==1)i++;return i};
  function add(P,Q) {
    if(!P||!Q)return P||Q;
    const [x,y]=P,[a,b]=Q;
    if(x===a&&mod(y+b,p)===0)return null;
    const slope=mod((x===a ? 3*x*x : b-y)*inv(x===a ? 2*y : a-x),p);
    const z=mod(slope*slope-x-a,p);
    return [z,mod(slope*(x-z)-y,p)];
  }
  function multiples(P,order) {
    const v=[null];for(let j=1;j<order;j++)v.push(add(v[j-1],P));
    if(add(v.at(-1),P)!==null)throw Error("incorrect order");
    return v;
  }
  const all=[null], dd=D%p;
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x**3+432*dd**2,p)===0)all.push([x,y]);
  const coords=new Map();
  const U=multiples(generators[0],orders[0]),V=multiples(generators[1],orders[1]);
  for(let i=0;i<U.length;i++)for(let j=0;j<V.length;j++){
    const id=key(add(U[i],V[j]));
    if(coords.has(id))throw Error("duplicate group element");
    coords.set(id,[i,j]);
  }
  const basisCoords=basis.map(([xn,xd,yn,yd])=>coords.get(key([mod(xn*inv(xd),p),mod(yn*inv(yd),p)])));
  if(basisCoords.some(x=>!x))throw Error("basis outside subgroup");
  const image=new Set(["0,0"]);
  for(const g of basisCoords){
    const old=[...image].map(x=>x.split(",").map(Number));
    for(let n=0;n<orders[0]*orders[1];n++)for(const [a,b] of old)
      image.add([mod(a+n*g[0],orders[0]),mod(b+n*g[1],orders[1])].join(","));
  }
  if(image.size!==coords.size)throw Error("basis fails to fill the claimed image");
  const rejected=all.filter(P=>P&&P[0]&&P[1]===mod((which==="b"?36:-36)*dd,p));
  return {p,root:which,curve_order:all.length,image_order:image.size,orders,generators,basis_coordinates:basisCoords,
          forbidden_points:rejected,forbidden_in_image:rejected.map(P=>coords.get(key(P))||null)};
}

function fraction(a,b) {
  let x=a,y=b;while(y)[x,y]=[y,x%y];return (a/x)+"/"+(b/x);
}

function jointCounts() {
  let exact=0,finite=0,count=0,rejected=0;
  for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)for(let d=0;d<6;d++){
    const i=mod(b+5*c+d,3),j=mod(a+2*c,3),r=mod(20*a+b+5*c+15*d,6);
    const bad=mod(a+4*c+5*d,6)===0 && mod(3*b+4*c+2*d,6)===2;
    count++;if(bad){rejected++;continue}
    const w2=r===4?4:7,f2=r===4?5:8;
    const w3=i===2&&j===2?0:i===1&&j===0?1:13,f3=w3===13?9:w3;
    exact+=w2*w3;finite+=f2*f3;
  }
  return {classes_mod_six:count,rejected_by_109:rejected,
          joint_full_excluded:fraction(count*91-exact,count*91),
          joint_finite_excluded:fraction(count*72-finite,count*72)};
}

const rows=[field(19,"b",[[4,2],null],[9,1]),field(109,"c",[[26,89],[40,45]],[18,6])];
if(JSON.stringify(rows[0].forbidden_in_image)!=="[null,null,null]" ||
   JSON.stringify(rows[1].forbidden_in_image)!=="[[12,2],[6,2],[0,2]]" ||
   JSON.stringify(rows[1].basis_coordinates)!=="[[1,0],[12,3],[4,4],[17,2]]")throw Error("group coordinate mismatch");
const auxiliary=[7,19,67,109,199].map(p=>{
  const residue=mod(p<=67?D:-D,p),cube=new Set(Array.from({length:p},(_,i)=>i**3%p));
  return {p,residue,is_cube:cube.has(residue)};
});
console.log(JSON.stringify({fields:rows,auxiliary,joint:jointCounts()},null,2));
