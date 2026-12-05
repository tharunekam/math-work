"use strict";
const uniq = a => [...new Set(a)].sort((x,y)=>x-y);
const face = (...a) => uniq(a.flat());
const key = a => a.join(",");
const same = (a,b) => key(a)===key(b);
const sub = (a,b) => a.every(x=>b.includes(x));
const facets = a => a.map((_,i)=>a.filter((_,j)=>j!==i));
function choose(a,k) {
  if (!k) return [[]];
  if (a.length<k) return [];
  return a.flatMap((x,i)=>choose(a.slice(i+1),k-1).map(t=>[x,...t]));
}
function det(a) {
  const b=a.map(r=>r.map(BigInt)); let sign=1n, piv=1n;
  for (let i=0;i<b.length-1;i++) {
    let j=i; while(j<b.length && !b[j][i]) j++;
    if (j===b.length) return 0n;
    if(j!==i){[b[i],b[j]]=[b[j],b[i]];sign= -sign;}
    for(let x=i+1;x<b.length;x++)for(let y=i+1;y<b.length;y++)
       b[x][y]=(b[x][y]*b[i][i]-b[x][i]*b[i][y])/piv;
    piv=b[i][i];
  }
  return sign*(b.at(-1)?.at(-1)??1n);
}
function modRank(matrix,prime) {
  const a=matrix.map(r=>r.map(x=>(x+prime)%prime));
  let row=0;
  for(let c=0;c<(a[0]?.length??0)&&row<a.length;c++){
    let j=row;while(j<a.length&&!a[j][c])j++;
    if(j===a.length)continue;
    [a[j],a[row]]=[a[row],a[j]];
    let inv=1;while(inv*a[row][c]%prime!==1)inv++;
    for(let y=c;y<a[0].length;y++)a[row][y]=a[row][y]*inv%prime;
    for(let x=row+1;x<a.length;x++){
      const multiple=a[x][c];for(let y=c;y<a[0].length;y++)a[x][y]=(a[x][y]-multiple*a[row][y]+prime*prime)%prime;
    }
    row++;
  }
  return row;
}
function check(name,rows,tops) {
  const middles=[...new Map(tops.flatMap(facets).filter(h=>rows.some(r=>sub(r,h))).map(h=>[key(h),h])).values()];
  const d=middles.map(h=>tops.map(t=>{const i=facets(t).findIndex(g=>same(g,h));return i<0?0:(-1)**i;}));
  const histogram={};for(const selection of choose(d,tops.length)){
    const z=det(selection),k=(z<0n?-z:z).toString();histogram[k]=(histogram[k]??0)+1;
  }
  return {name,rows,tops,middleCount:middles.length,columnCount:tops.length,rankMod2:modRank(d,2),
          rankMod3:modRank(d,3),maximalMinorMagnitudes:histogram};
}
function roof(){
  const Y=[0,1,2,3], bits=["000","011","101","110"], ex=[4,5,6,7],rows=[1,2,3].map(j=>Y.filter(x=>x!==j));
  const tops=ex.map(x=>face(Y,x)); rows.forEach((r,i)=>["0","1"].forEach(b=>tops.push(face(r,ex.filter((_,j)=>bits[j][i]===b)))));
  return check("three rows under one common chamber",rows,tops);
}
function coreTriangle(){
  const K=[0,1], a=[2,3,4], xs=[5,6,7,8,9,10];
  const rows=a.map(j=>face(K,j)),tops=[];
  for(let i=0;i<6;i++){tops.push(face(K,a[i%3],a[(i+1)%3],xs[i]));tops.push(face(K,a[i%3],xs[(i+5)%6],xs[i]));}
  return check("triangle over a common core with winding two",rows,tops);
}
function folded(){
  const rows=[[0,1,2],[0,2,3],[0,3,4],[0,4,5]],tops=[[0,1,2,4,5]];
  for(const [first,last,fresh] of [[5,1,6],[4,2,7]]){
    tops.push(face(rows[0],first,fresh),face(rows[3],last,fresh));
    for(let i=0;i<3;i++)tops.push(face(rows[i],rows[i+1],fresh));
  }
  return check("nongeodesic induced path on four rows",rows,tops);
}
function oneEdge(cross){
  const rows=[[0,1,2],[0,1,3],[0,4,5]], [r,s,t]=rows;
  const tops=[face(r,t),face(s,t),face(t,2,8),face(t,3,8)];
  for(const [a,b,f] of [[4,cross?5:4,6],[5,cross?4:5,7]]){
    tops.push(face(r,a,f),face(r,s,f),face(s,b,f));
  }
  return check("one adjacent pair, two shared outside columns "+(cross?"crossed":"parallel"),rows,tops);
}
function nonAdjacent(cross){
  const rows=[[0,1,2],[0,3,4],[0,5,6]],tops=[face(rows[0],rows[1]),face(rows[0],rows[2]),face(rows[1],rows[2])];
  for(let i=0;i<3;i++){
   const e=rows[(i+1)%3].slice(1),f=rows[(i+2)%3].slice(1);
   if(i===0&&cross)f.reverse();
   tops.push(face(rows[i],e[0],f[0]),face(rows[i],e[1],f[1]));
  }
  return check("three disjoint pairs over common core "+(cross?"crossed":"parallel"),rows,tops);
}
const answers=[roof(),coreTriangle(),folded(),oneEdge(false),oneEdge(true),nonAdjacent(false),nonAdjacent(true)];
if (typeof module!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(answers,null,2)+"\n");
if (typeof module!=="undefined") module.exports={face,facets,key,same,sub,det,modRank};
