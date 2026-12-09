// Exhaustive finite graph regression for ProtectedSetCoverSuspensions.md.
// All three-element, three-set incidence matrices with nonempty rows.
// Run with node; checks actual triangles and binary boundary nullity.
function verify(){
  const rank=(columns)=>{const basis=new Map();for(let x of columns){while(x!==0n){const bit=x.toString(2).length-1;if(basis.has(bit))x^=basis.get(bit);else{basis.set(bit,x);break}}}return basis.size};
  let instances=0,deletions=0,faceChecks=0,totalFaces=0;
  for(let a=1;a<8;a++)for(let b=1;b<8;b++)for(let c=1;c<8;c++){
    const masks=[a,b,c], vertices=[], edges=new Map(), expected=new Set();
    const v=(color)=>{vertices.push(color);return vertices.length-1};
    const pair=(i,j)=>i<j?`${i},${j}`:`${j},${i}`;
    const tri=(i,j,k)=>[i,j,k].sort((x,y)=>x-y).join(",");
    const add=(i,j)=>{const k=pair(i,j);if(!edges.has(k))edges.set(k,edges.size);if(vertices[i]===vertices[j])throw Error("not tripartite");return k};
    const marked=Array.from({length:3},()=>[v(0),v(1)]), markedKeys=marked.map(([i,j])=>add(i,j));
    for(let i=0;i<3;i++){
      const rim=[];
      for(let j=0;j<3;j++)if(masks[i]&(1<<j))rim.push(...marked[j],v(0),v(1));
      const top=v(2),bottom=v(2);
      for(let j=0;j<rim.length;j++){
        const x=rim[j],y=rim[(j+1)%rim.length];
        add(x,y);add(top,x);add(bottom,x);
        expected.add(tri(top,x,y));expected.add(tri(bottom,x,y));
      }
    }
    const faces=[];
    for(let i=0;i<vertices.length;i++)for(let j=i+1;j<vertices.length;j++)if(edges.has(pair(i,j)))for(let k=j+1;k<vertices.length;k++)if(edges.has(pair(i,k))&&edges.has(pair(j,k)))faces.push([pair(i,j),pair(i,k),pair(j,k)]);
    if(faces.length!==expected.size)throw Error("extra/missing triangles");
    for(const face of faces){const verts=[...new Set(face.flatMap(k=>k.split(",").map(Number)))];if(!expected.has(tri(...verts)))throw Error("unexpected triangle");faceChecks++}
    totalFaces+=faces.length;
    for(let del=0;del<8;del++){
      const deleted=new Set(markedKeys.filter((_,j)=>del&(1<<j)));
      const keep=faces.filter(f=>!f.some(k=>deleted.has(k)));
      const cols=keep.map(f=>f.reduce((z,k)=>z|(1n<<BigInt(edges.get(k))),0n));
      const nullity=keep.length-rank(cols);
      const uncovered=masks.filter(m=>(m&del)===0).length;
      if(nullity!==uncovered)throw Error(`nullity ${nullity} != ${uncovered}`);
      deletions++;
    }
    instances++;
  }
  return {instances,deletions,faceChecks,totalFaces,failures:0,field:"GF(2)"};
}
console.log(JSON.stringify(verify(),null,2));
