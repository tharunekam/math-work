function independent(data){
 const D=BigInt(data.D),C=x=>x*x*x,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},rat=(a,b)=>{let g=gcd(a,b);return [a/g,b/g]},key=p=>p.join("/"), rr=data.representations.map(v=>({a:BigInt(v.u),b:BigInt(v.v),c:BigInt(v.c),mask:v.mask}));
 const ps=[151,139,127,109,103,97,79,73,67,61,43,37,31,19,13,7], cube=ps.map(p=>new Set(Array.from({length:p},(_,i)=>i*i*i%p))),mod=(n,p)=>Number(n%BigInt(p)), residue=p=>ps.map(q=>[mod(C(p[0]%BigInt(q)),q),mod(C(p[1]%BigInt(q)),q)]);
 const centers=new Set(),leaves=new Set(),rows=[];
 for(const v of rr){if(!(v.a>v.b&&v.b>0n&&v.c>0n&&gcd(gcd(v.a,v.b),v.c)===1n&&C(v.a)-C(v.b)===D*C(v.c)))throw Error("bad representation");
 for(let s=0;s<2;s++){let a=s?v.b:v.a,b=s?v.a:v.b;const k=key(rat(b,a));if(centers.has(k))throw Error("repeated center");centers.add(k);rows.push({v,a,b,k,sign:s,neighbors:[]})}}
 let edges=0,crossEdges=0,wedges=0,novel=0,reject=0,survivors=0,nonpositive=0,triangles=[];
 for(const row of rows){for(const u of rr){if(row.v===u)continue;let {a,b,v,sign}=row,p=rat((sign?u.b:u.a)*v.c,a*u.c),z=rat((sign?u.a:u.b)*v.c,a*u.c),q=key(p);if(centers.has(q)||leaves.has(q))throw Error("not disjoint stars");leaves.add(q);const N=C(b)*C(p[1])+C(p[0])*C(a)-C(a)*C(p[1]);if(N<=0n||N*C(z[1])!==C(z[0])*C(a*p[1]))throw Error("edge identity");let m=v.mask&u.mask&7;if(!m)crossEdges++;row.neighbors.push({p,m,res:residue(p)});edges++}}
 function integerCube(n){let low=0n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/3));while(low+1n<hi){let m=(low+hi)/2n;if(C(m)<=n)low=m;else hi=m}return C(hi)===n||C(low)===n}
 for(const row of rows){let nb=row.neighbors;for(let i=0;i<nb.length;i++)for(let j=i+1;j<nb.length;j++){wedges++;let u=nb[i],v=nb[j];if(u.m&v.m)continue;novel++;let bad=false;for(let k=0;k<ps.length;k++){let [a,b]=u.res[k],[c,d]=v.res[k],p=ps[k],x=((a*d+c*b-b*d)%p+p)%p;if(!cube[k].has(x)){bad=true;break}}if(bad){reject++;continue}survivors++;let [a,b]=u.p,[c,d]=v.p,N=C(a*d)+C(c*b)-C(b*d);if(N<=0n){nonpositive++;continue}if(integerCube(N))triangles.push([row.k,key(u.p),key(v.p)])}}
 const out={representations:rr.length,centers:centers.size,uniqueLeaves:leaves.size,edges,crossEdges,wedges,novel,reject,survivors,nonpositive,triangles};
 for(const [a,b] of [["edges","edges"],["crossEdges","rank4Edges"],["wedges","wedges"],["novel","rank4Wedges"],["reject","modRejected"],["survivors","exactTests"],["nonpositive","nonpositive"]])if(out[a]!==data[b])throw Error("count disagreement "+a);
 if(out.triangles.length!==data.triangles.length)throw Error("triangle disagreement");return out;
}
console.log(JSON.stringify(independent(JSON.parse(require('fs').readFileSync(process.argv[2] || 'results.json','utf8'))),null,2));
