"use strict";
function audit() {
  const C={};
  const inc=(k,n=1)=>C[k]=(C[k]||0)+n;
  const ok=(b,msg)=>{if(!b)throw Error(msg)};
  const parity=x=>{let z=0;while(x){z^=x&1;x>>=1}return z};
  const planeCache=new Map();
  const plane=(x,y,z)=>[x^y,x^z,y^z].sort((a,b)=>a-b).join(",");
  const planes=d=>{
    if(!planeCache.has(d)){const p=new Set();for(let u=1;u<1<<d;u++)for(let v=u+1;v<1<<d;v++)p.add([u,v,u^v].sort((a,b)=>a-b).join(","));planeCache.set(d,[...p].map(x=>x.split(",").map(Number)))}
    return planeCache.get(d)
  };
  const pcount=(d,S)=>planes(d).filter(p=>S.every(s=>p.some(u=>parity(s&u)))).length;
  const ordered=(d,S)=>{let n=0;for(let u=1;u<1<<d;u++)for(let v=1;v<1<<d;v++)if(u!==v&&S.every(s=>parity(s&u)||parity(s&v)))n++;return n};
  const Z=j=>(3n**BigInt(j)+3n*(-1n)**BigInt(j))/4n;
  const U=j=>(3n**BigInt(j)-(-1n)**BigInt(j))/4n;
  const calc=(d,t,l)=>3n**BigInt(d-t-l)*Z(t+l)-6n*3n**BigInt(d-3-l)*([0,3].includes(t)?Z(l):U(l));
  for(let d=4;d<=64;d++)for(let t=0;t<4;t++)for(let l=0;l<=d-3;l++){
    if(t+l<2||(t===3&&l===0))continue;
    const a=calc(d,t,l),b=4n*3n**BigInt(d-3);
    ok(a>=b&&((a===b)===(t===2&&l===1)),"uniform bound");inc("uniform_bound");
    if(d<=9){let q=0;const N=3**d;for(let k=0;k<N;k++){let x=k,rows=[];for(let j=0;j<d;j++){rows.push(1+x%3);x=Math.floor(x/3)}if(!(rows[0]^rows[1]^rows[2]))continue;let z=0;for(let j=0;j<t;j++)z^=rows[j];for(let j=3;j<3+l;j++)z^=rows[j];q+=z===0?1:0}ok(BigInt(q)===a,"direct row count");inc("row_assignments",N)}
    if(d<=6){const S=[...Array.from({length:d},(_,i)=>1<<i),7,((1<<t)-1)|(((1<<l)-1)<<3)];const p=pcount(d,S);ok(BigInt(6*p)===21n*3n**BigInt(d-3)-a-3n*BigInt((t+l)%2),"rank two formula");ok(ordered(d,S)===6*p,"ordered count");inc("rank_two")}
  }
  const seed=[1,2,4,7,8],tables={3:[3,3,4,4,4,4,5,5,4],9:[4,4,4,5,5,5,5,5,5],15:[4,4,4,5,5,5,5,5,5]};
  for(const x of [3,9,15]){
    const S=[...seed,x],cnt={};for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){const z=S[i]^S[j];cnt[z]=(cnt[z]||0)+1}
    ok(cnt[x===15?7:1]===1,"unique pair");const got=[];
    for(let z=1;z<16;z++)if(!S.includes(z)){const T=[...S,z],p=pcount(4,T);ok(ordered(4,T)===6*p,"two counts");got.push(p);inc("second_extra")}
    ok(JSON.stringify(got)===JSON.stringify(tables[x]),"table");
  }
  const binRank=vs=>{const piv=new Map();for(let v of vs){while(v){const i=v.toString(2).length-1;if(piv.has(i))v^=piv.get(i);else{piv.set(i,v);break}}}return piv.size};
  const geom=new Map(planes(4).map((p,i)=>[p.join(","),1n<<BigInt(i)]));
  const hist={};
  for(let mask=0;mask<65536;mask++){
    const A=[];for(let x=0;x<16;x++)if(mask>>x&1)A.push(x);if(A.length!==8)continue;
    const S=[];let max=0;for(let s=0;s<16;s++){let a=0;for(let x=0;x<16;x++)a+=((mask>>x&1)?1:-1)*(1-2*parity(s&x));if(a){S.push(s);max=Math.max(max,Math.abs(a))}}
    ok(!S.includes(0),"balance");const d=binRank(S.map(BigInt)),M=pcount(4,S),D=Array.from({length:15},(_,i)=>i+1).filter(u=>S.every(s=>parity(s&u))).length;
    const k=[d,D,M].join(",");hist[k]=(hist[k]||0)+1;inc("balanced_shapes");
    if(d===4&&D){ok(M===7&&D===1&&S.length===8&&max===12,"sharp graph");inc("sharp_shapes")}
    if(d===4&&!D)ok(M<=5,"no anti");
    const rows=[],P=new Set(),Ds=new Set();
    for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){
      Ds.add(A[i]^A[j]);for(let k=j+1;k<8;k++){
        P.add(plane(A[i],A[j],A[k]));for(let l=k+1;l<8;l++){const a=A[i],b=A[j],c=A[k],d=A[l];rows.push(geom.get(plane(a,b,c))^geom.get(plane(a,b,d))^geom.get(plane(a,c,d))^geom.get(plane(b,c,d)));inc("tetrahedra")}
      }
    }
    ok(P.size+M===35&&Ds.size+D===15,"direct geometry");
    if(binRank(A.map(x=>BigInt(x^A[0])))===4){const E=binRank(rows);ok(24-E===M-D,"full rank identity");if(d>=4)ok(24-E<=6&&((24-E===6)===Boolean(D)),"third stratum");inc("full_span_rank")}
  }
  ok(hist["4,1,7"]===1920&&hist["4,0,2"]===10080,"histogram");
  for(let d=5;d<100;d++)for(let k=0;k<40;k++){const h=1n<<BigInt(k),H=h<<BigInt(d-4);ok(17n*3n**BigInt(d-3)*h*h-3n*h<3n*(15n*H*H-3n*H),"rank comparison");inc("large_rank_comparisons")}
  return {counts:C,dimension4_histogram:hist};
}
const first=audit(), second=audit();
if(JSON.stringify(first)!==JSON.stringify(second))throw Error("replay mismatch");
console.log(JSON.stringify(first));
