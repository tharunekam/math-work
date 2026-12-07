// Exact four-subsets of the dodecagon with center. Radius is chord index 2.
export function check(){
 const clockwise=(S,j)=>((S<<j)&4095)|(S>>>(12-j));
 const word=a=>a.reduce((v,i)=>v|(1<<i),0);
 const near=word([0,1,2,3]),far=word([0,2,5,7]),turns=Array.from({length:12},(_,i)=>i);
 const rows=[],byType=[0,0,0],profiles={};
 for(let S=0;S<4096;S++){
  const seats=turns.filter(i=>S&(1<<i));if(seats.length!==4)continue;
  const m=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<i;j++){const d=seats[i]-seats[j];m[Math.min(d,12-d)]++;}m[2]+=4;
  const rare=m.filter(x=>x>0&&x<=5).length;
  const type=[0x555,0xaaa].some(x=>(S&x)===S)?0:turns.some(j=>clockwise(near,j)===S)?1:turns.some(j=>clockwise(far,j)===S)?2:null;
  if((type!==null)!==(rare===2))throw Error('shape discrepancy');
  if(type===null)continue;
  byType[type]++;const key=m.filter(x=>x>0).sort((a,b)=>a-b).join(',');
  profiles[key]=(profiles[key]||0)+1;rows.push(S);
 }
 return {subsets:495,minimizers:rows.length,hexagon_four_subsets:byType[0],adjacent_dodecagon_subsets:byType[1],separated_dodecagon_subsets:byType[2],profiles,decimal_masks:rows};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_five_centered.mjs'))console.log(JSON.stringify(check(),null,2));
