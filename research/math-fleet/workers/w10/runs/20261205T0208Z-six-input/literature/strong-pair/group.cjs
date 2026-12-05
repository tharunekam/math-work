const fs=require('fs');
const kernel=fs.readFileSync(__dirname+'/../published-dn.cjs','utf8').split("const fs = require('fs');")[0];
const {Q,q,j,cmp,V,sq,neg,pointadd,cliqueNormalization}=new Function(kernel+'return {Q,q,j,cmp,V,sq,neg,pointadd,cliqueNormalization};')();
const read=z=>q(...z.split('/').map(BigInt));
function calc(r,radius){
 const F=r.F.map(BigInt), rs=r.roots.map(read), raw=r.raw.map(read);
 const G=r.xs.map((s,i)=>[read(s),read(r.ys[i])]);
 if(!G.every(([x,y])=>cmp(sq(y),V(F,x))===0)||rs.some(x=>V(F,x)[0]))throw Error('bad seed');
 const tor=rs.map(x=>[x,Q(0)]),map=new Map(raw.map(x=>[j(x),x]));let words=0;
 const pre=G.map(P=>{let a=[null];for(let k=1;k<=radius;k++)a.push(pointadd(F,a[k-1],P));return a});
 function save(P){if(!P)return;for(let z of [null,...tor]){const v=pointadd(F,P,z);if(v&&v[1][0])map.set(j(v[0]),v[0])}}
 function rec(i,k,P,used){
  if(i===G.length){if(used){words++;save(P)}return}rec(i+1,k,P,used);
  for(let m=1;m<=k;m++){let S=pre[i][m];rec(i+1,k-m,pointadd(F,P,S),true);if(used)rec(i+1,k-m,pointadd(F,P,S?[S[0],neg(S[1])]:null),true)}
 }
 rec(0,radius,null,false);
 const v=cliqueNormalization(rs,[...map.values()],6);
 return {radius,words,...v.stats,hits:v.ys};
}
const radius=Number(process.argv[2]||2);
if(process.argv[3]){
 const records=JSON.parse(fs.readFileSync(__dirname+'/'+process.argv[3],'utf8'));
 for(let m of records)console.log(j({uv:m.uv,sourceN:m.n,k:m.k,...calc(m.curve,radius)}));
}else{const rows=fs.readFileSync(__dirname+'/models.jsonl','utf8').trim().split('\n').map(x=>JSON.parse(x));
for(let row of rows)for(let m of row.models||[])if(m.curve)console.log(j({sourceN:row.n||row.id,k:m.k,...calc(m.curve,radius)}));

}
