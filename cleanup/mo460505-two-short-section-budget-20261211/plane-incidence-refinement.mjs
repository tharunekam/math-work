// Exact arithmetic relaxation; no geometric realizability claimed.
function audit(){
 const rows=[];
 for(let E=0;E<=6;E++){
  const profiles=[];
  for(let U=0;U<=13;U++)for(let X=0;2*X+3*U<=21+E;X++)for(let Fs=0;Fs<=21+3*E-3*U;Fs+=3){
   const Ft=21+3*E-3*U-Fs;
   if(Fs<E||Ft<E)continue;
   if(Fs<=6&&Ft<=6&&(Fs!==E||Ft!==E||E%3!==0))continue;
   if(E===0&&((Fs>0&&Fs<9)||(Ft>0&&Ft<9)))continue;
   profiles.push({U,X,Fs,Ft});
  }
  const max=f=>Math.max(...profiles.map(f));
  const moment=max(p=>126+9*p.U+3*p.X+3*(E*E+3*E)/2);
  const splitMoment=E>=2?max(p=>126+9*p.U+3*p.X+3*((E-1)**2+1+3*E)/2):null;
  rows.push({E,profiles:profiles.length,Umax:max(p=>p.U),mmax:max(p=>Math.floor((11+p.U+E)/4)),moment,D:Math.floor(moment/4),splitMoment,splitD:splitMoment===null?null:Math.floor(splitMoment/4)});
 }
 if(JSON.stringify(rows.map(p=>[p.Umax,p.mmax,p.D,p.splitD]))!==JSON.stringify([[7,4,47,null],[4,4,45,null],[5,4,49,48],[8,5,56,54],[6,5,57,55],[7,5,63,60],[9,6,72,68]]))throw Error("bound mismatch");
 return rows;
}
console.log(JSON.stringify(audit(),null,2));
