function mulP(v,w,m){const [a,b,c]=v,[d,e,f]=w;const norm=x=>(x%m+m)%m;return [a*d+18*(b*f+c*e),a*e+b*d-3*(b*f+c*e)+18*c*f,a*f+b*e+c*d-3*c*f].map(norm);}
function mordellThueAudit(){
 const norm=(a,b,c)=>(a-6*c)*a*a+3*a*b*b-54*a*b*c+9*a*c*c+18*b*b*b+54*b*c*c+324*c*c*c;
 const residues=[], units=[];let tested=0;
 for(let c=-24;c<=24;c++)for(let b=-115;b<=115;b++){
  const q=Math.floor((-2242000*b-5026564*c)/1000000);
  for(let i=0;i<=2;i++){const a=q+i;tested++;if(norm(a,b,c)===1)units.push([a,b,c]);}
 }
 const U=[-71,7,11];let z=[1,0,0];
 for(let n=0;n<24;n++){residues.push(z.map(x=>x%29));z=mulP(z,U,841);}
 const times=residues.flatMap((v,n)=>v[2]===0?[n]:[]);
 if(times.join()!=='0'||z.join()!=='407,348,203'||units.length!==2)throw Error('certificate mismatch');
 return {thetaInterval:['2242/1000','2243/1000'],coefficientBounds:{absB:115,absC:24},tested,normOneCandidates:units,mod29Powers:residues,allowedExponents:times,power24Mod841:z};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(mordellThueAudit(),null,2));
