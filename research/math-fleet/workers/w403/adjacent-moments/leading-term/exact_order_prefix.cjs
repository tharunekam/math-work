'use strict';

function moment(row,d) {
  let coefficient=1n, sum=1n;
  for(let j=1;j<row.length;j++){
    coefficient*=BigInt(d+j-1);
    sum+=coefficient*row[j];
  }
  return sum;
}

function addMark(st,e) {
  const v=1n<<BigInt(e), row=st.row.slice();
  row.push(0n);
  for(let j=row.length-1;j>0;j--) row[j]+=row[j-1]*v;
  return {row, exponents:[...st.exponents,e], sum:st.sum+e};
}

function enclose(st,order,capacity,last) {
  const k=st.row.length-1, r=order-k;
  const a=moment(st.row,r+1);
  let denominator=1n<<BigInt(st.sum);
  for(let j=0;j<k;j++) denominator*=BigInt(order-j);
  if(k===capacity) return [a,denominator,a,denominator];
  const width=(1n<<BigInt(last+2))-1n;
  const common=BigInt(r)*width;
  return [a,denominator,a*common+4n*moment(st.row,r),denominator*common];
}

function decide(p,q,R,heads,limit=150) {
  const [pl,pu]=heads[p].map(BigInt), [ql,qu]=heads[q].map(BigInt);
  const base=addMark({row:[1n],exponents:[],sum:0},R);
  let frontier=[[base,base]];
  const stages=[];
  let nodes=0;
  for(let h=R;h<=limit&&frontier.length;h++){
    const next=[];
    let discarded=0;
    for(const [S,T] of frontier){
      nodes++;
      const [a,b,A,B]=enclose(S,p,p,h);
      const [d,e,D,E]=enclose(T,q,q-2,h);
      if(pl*a*E>qu*D*b||ql*d*B>pu*A*e){discarded++;continue}
      const diff=moment(T.row,3)-moment(S.row,1);
      if(diff% (1n<<BigInt(h+1))!==0n)throw Error('Incompatible prefix');
      const mismatch=Number((diff>>BigInt(h+1))&1n);
      for(const t of [0,1]){
        const s=t^mismatch;
        if(s&&S.row.length-1===p||t&&T.row.length-1===q-2)continue;
        next.push([s?addMark(S,h+1):S,t?addMark(T,h+1):T]);
      }
    }
    stages.push([h,frontier.length,discarded,next.length]);
    frontier=next;
    if(frontier.length>20000)throw Error('Frontier exceeds budget');
  }
  return {ordinary:p,exceptional:q-2,minimum_exponent:R,nodes,
    remaining:frontier.length,stages,example:frontier.length?frontier[0].map(a=>a.exponents):null};
}
module.exports={decide};
