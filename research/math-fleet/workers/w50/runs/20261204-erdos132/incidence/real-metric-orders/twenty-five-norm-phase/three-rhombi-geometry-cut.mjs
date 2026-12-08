// Three rhombi with all three digit distances in one norm, at most seven observed hues.
// Returns the orientation bits which the exact known-level and seventh-level frequency tests retain.
const exceptionalCaps=[{"T1":2,"TS":2,"TT":0,"TR":0,"TV":0,"R1":2,"RS":0,"RT":0,"RR":0,"RV":0},{"T1":3,"TS":0,"TT":0,"TR":0,"TV":0,"R1":0,"RS":0,"RT":0,"RR":0,"RV":0}];
export function threeRhombiChart(U,H,R,T2,T1,marked,angles,exactSlack,allowed,W,L){
 const ids=U.map((_,i)=>i).filter(i=>R>>i&1);if(ids.length!==3)return allowed;
 const [a,b,c]=ids,h=H[a][b];if(H[b][c]!==h||H[c][a]!==h)return allowed;
 const type=i=>R>>i&1?"R":marked>>i&1?"T":angles>>i&1?"V":T1>>i&1?"1":T2>>i&1?(exactSlack?"S":"U2"):"U3";
 const size={R:4,T:3,V:3,S:2,"1":1,U2:2,U3:3},isMark=t=>t==="R"||t==="T";
 let nonmedian=0,median=0;const extra=exceptionalCaps.map(()=>0);
 for(let i=0;i<U.length;i++)for(let j=0;j<i;j++)if(H[i][j]===h){
  let t=type(i),s=type(j);if(!isMark(t)&&isMark(s))[s,t]=[t,s];
  if(isMark(t)){
   const unknown=s==="U2"||s==="U3",w=unknown?size[s]:1;nonmedian+=w;
   median+=t==="R"&&(s==="R"||s==="V")||t==="V"&&s==="R"?2:w;
   const label=t+(unknown?"1":s);for(let k=0;k<extra.length;k++)extra[k]+=w*exceptionalCaps[k][label];
  }else{const n=size[s]*size[t];nonmedian+=n;median+=n;for(let k=0;k<extra.length;k++)extra[k]+=n;}
 }
 const nbits=h===2||h===3?31:992,mbits=1023^nbits;
 if(W[h]<8*L&&nonmedian<L&&(W[h]<7*L||Math.max(...extra)<L))allowed&=~nbits;
 if(W[h]<7*L&&median<L)allowed&=~mbits;return allowed;
}
