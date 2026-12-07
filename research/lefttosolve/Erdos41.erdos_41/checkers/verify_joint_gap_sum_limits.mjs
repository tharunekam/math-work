function powersetSmall(v,cap) {
  const out=[[]];for(const k of v){for(const s of out.slice())if(s.length<cap)out.push(s.concat(k));}return out;
}
function sums(row) {
  const S=new Set();for(const a of row)for(const b of row)S.add(a+b);return S;
}
function differences(row) {
  const D=new Set();for(const a of row)for(const b of row)if(a>b)D.add(a-b);return D;
}
function native(row) {
  const A=new Set(row),D=differences(row),S=sums(row);
  const tr=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++)tr.add(row[i]+row[j]+row[k]);
  if(tr.size!==row.length*(row.length+1)*(row.length+2)/6)throw Error('not B3');
  let mixed=0,unsigned=0,positiveHits=0;
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++){
    const a=row[i],b=row[j];
    for(let n=1;n<=row.at(-1);n++){
      const u=D.has(n)&&S.has(n+a+b),v=A.has(n+a)||A.has(n+b);
      if(u!==v)throw Error('cross law');mixed++;if(u)positiveHits++;
    }
    if(a===b)continue;
    for(let n=0;n<=2*row.at(-1);n++){
      if((S.has(n)&&S.has(n+a-b))!==A.has(n-b))throw Error('sum law');unsigned++;
    }
  }
  return {sites:row.length,mixed,unsigned,positiveHits};
}
function symbolic(F,Dout,Sout) {
  const dimension=2+Dout.length+Sout.length;
  const term=(cc,qq,index,m)=>{const v=Array(dimension).fill(0);v[0]=cc;v[1]=qq;if(index>=0)v[index]=m;return v;};
  const atoms=F.map(x=>term(x,0,-1,0));
  Dout.forEach((x,i)=>{const k=2+i;atoms.push(term(0,0,k,1),term(x,1,k,1));});
  Sout.forEach((x,i)=>{const k=2+Dout.length+i;atoms.push(term(0,0,k,1),term(x,1,k,-1));});
  const seen=new Set();
  for(let i=0;i<atoms.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const token=atoms[i].map((v,m)=>v+atoms[j][m]+atoms[k][m]).join(',');
    if(seen.has(token))return false;seen.add(token);
  }
  return true;
}
function finiteConverse() {
  const total=1<<13;let ordinary=0,notSidon=0;
  for(let mask=1;mask<total;mask++){
    const row=Array.from({length:13},(_,i)=>i).filter(i=>mask&(1<<i));
    const S=sums(row),D=differences(row);
    if(D.size!==row.length*(row.length-1)/2)notSidon++;
    const seen=new Set();let b3=true;
    for(let i=0;i<row.length&&b3;i++)for(let j=0;j<=i&&b3;j++)for(let k=0;k<=j;k++) {
      const x=row[i]+row[j]+row[k];if(seen.has(x)){b3=false;break;}seen.add(x);
    }
    const native=[...D].every(d=>[...S].filter(x=>S.has(x+d)).length===row.length);
    if(native!==b3)throw Error('finite characterization mismatch');
    if(b3)ordinary++;
  }
  return {sets:total-1,ordinary,notSidon};
}
function main(){
  const F=[0,1,4],D=differences(F),S=sums(F),shapes=powersetSmall([-2,-1,0,1,2,3,4,5,6,7],2);
  let tested=0,accepted=0;
  function good(X) {return X.every((x,i)=>X.slice(i+1).every(y=>!D.has(y-x)));}
  for(const X of shapes)for(const Y of shapes){
    const can=good(X)&&good(Y)&&X.every(d=>Y.every(s=>!S.has(s-d)));
    const actually=symbolic(F,X,Y);if(actually!==can)throw Error('mixed gadget mismatch');
    tested++;if(can)accepted++;
  }
  const nativeTests=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  return {finiteConverse:finiteConverse(),symbolicFamilies:tested,freeSignedFamilies:accepted,nativeRows:nativeTests.map(native)};
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));