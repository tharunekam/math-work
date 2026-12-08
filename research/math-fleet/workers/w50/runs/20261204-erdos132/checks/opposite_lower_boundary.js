function replay(){
 let squareCases=0,heights=0,diffs=0,gridPairs=0,bisectorPairs=0,anchorIdentities=0;
 const mod=(x,m)=>(x%m+m)%m;
 for(let a=0;a<8;a++)for(let b=0;b<8;b++){
  if(mod(a*a-7*b*b,8)===0&&(a%2!==0||b%2!==0))throw Error("squareclass");
  squareCases++;
 }
 const v2=(n)=>{if(n<0n)n=-n;let v=0;while(n%2n===0n){if(n===0n)throw Error("zero");n/=2n;v++;}return v;};
 for(let a=1;a<=64;a++)for(let b=0;b<a;b++)if((a+b)%2===1){
  const A=2n**BigInt(a),C=2n**BigInt(a-b),N=4n*A*A-(C-1n)**2n;
  if(N%8n!==7n)throw Error("height class");
  heights++;
 }
 for(let m=0;m<=64;m++)for(let n=0;n<=64;n++)if(m!==n){
  const d=4n**BigInt(m)-4n**BigInt(n);
  if(v2(d)%2!==0)throw Error("non-even difference");
  diffs++;
 }
 const q=(x,y)=>mod(x*x+y*y,3),bis=[],mixed=[];
 for(let x=0;x<3;x++)for(let y=0;y<3;y++){
  const a=q(x,y),b=q(x-1,y);
  if((a===b)!==(x===2))throw Error("bisector");
  if(a===b)bis.push([x,y]);else if(a!==0&&b!==0)mixed.push([x,y]);
  gridPairs++;
 }
 for(let i=0;i<bis.length;i++)for(let j=0;j<i;j++){
  if(q(bis[i][0]-bis[j][0],bis[i][1]-bis[j][1])!==1)throw Error("line norm");
  bisectorPairs++;
 }
 if(bis.length!==3||mixed.length!==4)throw Error("support");
 // Scale all x/y and base coordinates by 2 to keep integral.
 for(let p=1n;p<=8n;p++)for(let q=1n;q<=8n;q++)for(let h=1n;h<=8n;h++)for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++){
  const L=(2n*x+p)**2n+4n*y*y,R=(2n*x-p)**2n+4n*y*y;
  const U=(2n*x+q)**2n+4n*(y-h)**2n,V=(2n*x-q)**2n+4n*(y-h)**2n;
  if(q*L+p*V!==q*R+p*U)throw Error("affine balance");
  if(L-R!==8n*p*x||U-V!==8n*q*x)throw Error("difference");
  anchorIdentities++;
 }
 return {scope:"exact mod-eight obstruction, dyadic difference grades, finite F3 support and trapezoid balance; not Lean receipt",mod_eight_cases:squareCases,dyadic_height_cases:heights,power_difference_checks:diffs,residue_support_points:gridPairs,bisector_pair_checks:bisectorPairs,bisector_points:bis.length,mixed_color_points:mixed.length,trapezoid_balance_checks:anchorIdentities,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
