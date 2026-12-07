'use strict';
function build(n,w){
 const U=1000000000n,G=1000000n,F=G+1n,N=BigInt(n),ceil=(x,y)=>x>=0n?(x+y-1n)/y:x/y,down=(x,y)=>-ceil(-x,y);
 const lo=[],hi=[],sl=[],sh=[],peak=Array(n).fill(0),base=[],cross=[];
 for(let i=0;i<n;i++){const L=[],H=[],SL=[],SH=[];let sq=0;
  for(let d=0;d<n;d++){let sum=0n,ss=0n,mx=0n;if(d){for(const j of [i-d,i+d])if(j>=0&&j<n){const x=w[i]*w[j];sum+=x;ss+=x*x;if(x>mx)mx=x;}}
   L.push(Number(sum*G**2n/(U*N**2n*F**2n)));H.push(Number(ceil(sum*F**2n,U*N**2n*G**2n)));
   SL.push(Number(ss*G**4n/(U**3n*N**3n*F**4n)));SH.push(Number(ceil(ss*F**4n,U**3n*N**3n*G**4n)));
   peak[d]=Math.max(peak[d],Number(ceil(mx*F**2n,U*N*G**2n)));sq+=d*d*SH[d];
  }if(!Number.isSafeInteger(sq))throw Error('row calibration width');lo.push(L);hi.push(H);sl.push(SL);sh.push(SH);base.push(sq);
 }
 for(let d=0;d<n;d++){let a=0n,b=0n;for(let i=0;i<n;i++){a+=BigInt(lo[i][d]-d*sh[i][d]);b+=BigInt(hi[i][d]-d*sl[i][d]);}cross.push([Number(down(a,N)),Number(ceil(b,N))]);}
 return {lo,hi,sl,sh,peak,base,cross};
}
function value(n,word,m,naturalOverlap) {
 let bl=0,bh=0,square=0n,neg=0,absolute=0,rowSquare=Math.max(...m.base),maxEntry=0,minCross=0;
 for(let d=1;d<n;d++)maxEntry=Math.max(maxEntry,d*m.peak[d]);
 for(let k=0;k<word.length;k+=2){const d=word[k],j=word[k+1],x=j-d;maxEntry=Math.max(maxEntry,j*m.peak[d]);minCross+=x*m.cross[d][x<0?1:0];}
 for(let i=0;i<n;i++){let l=0,h=0,sa=0,sn=0,q=m.base[i];for(let k=0;k<word.length;k+=2){
  const d=word[k],j=word[k+1],x=j-d,s=j*j-d*d;l+=x*(x>0?m.lo[i][d]:m.hi[i][d]);h+=x*(x>0?m.hi[i][d]:m.lo[i][d]);
  sa+=Math.abs(x)*m.hi[i][d];if(x<0)sn-=x*m.hi[i][d];q+=s*(s>0?m.sh[i][d]:m.sl[i][d]);
 }if(![l,h,sa,sn,q].every(Number.isSafeInteger)||l>h)throw Error('row calibration overflow');
 bl=Math.min(bl,l);bh=Math.max(bh,h);square+=BigInt(Math.max(-l,h))**2n;neg=Math.max(sn,neg);absolute=Math.max(absolute,sa);rowSquare=Math.max(rowSquare,q);}
 const a=[bl,bh,Number((square+999999n)/1000000n),Math.max(0,naturalOverlap-2*neg),absolute,maxEntry,rowSquare,minCross];if(!a.every(Number.isSafeInteger))throw Error('final calibration precision');return a;
}
function aggregate(vals,ids){const less=[true,false,false,true,false,false,false,true],out=vals[ids[0]].slice();for(const i of ids)for(let j=0;j<out.length;j++)out[j]=less[j]?Math.min(out[j],vals[i][j]):Math.max(out[j],vals[i][j]);return out;}
function extend(src){
 const edits=[
  ['const B=down(div(max(raw,rawFloor),maxRow))','const B=down(div(max(raw,physical?max(rawFloor,q(physical[3],1000000000)):rawFloor),maxRow))'],
  ['const D=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1)));','const Dgrid=up(max(1,sub(add(mul(q(1724,1000),power(vmax,2)),mul(power(M,2),dr)),1))),D=physical?min(Dgrid,up(max(1,sub(mul(power(vmax,2),q(physical[5],1000000000)),1)))):Dgrid;'],
  ['const rowSquare=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow)));','const rowGrid=up(chosen.reduce((v,c)=>min(v,q(c.u[0],1000)),min(oldRowSquare,rawRow))),rowSquare=physical?min(rowGrid,up(max(0,sub(mul(power(vmax,4),q(physical[6],1000000000)),1)))):rowGrid;'],
  ['const finiteF=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned));','const Fgrid=chosen.reduce((v,c)=>min(v,sqrtup(q(c.g[0],1000))),min(lam,Fsigned)),finiteF=physical?min(Fgrid,up(add(mul(power(vmax,2),sqrtup(add(q(31159,100000),max(0,sub(power(rawF,2),mul(2,q(physical[7],1000000000))))))),varV))):Fgrid;'],
  ['signedOp=mul(min(rawF,mul(sqrtup(q(25550,1000)),rho)),power(vmax,2));','gridSigned=mul(min(rawF,mul(sqrtup(q(25550,1000)),rho)),power(vmax,2)),signedOp=physical?min(gridSigned,mul(q(physical[4],1000000000),power(vmax,2))):gridSigned;'],
  ['const evenCap=up(add(varV,block(topEven,mixEven)));','const evenOld=up(add(varV,block(topEven,mixEven))),evenCap=physical?min(evenOld,up(add(max(topEven,varV),signedOp))):evenOld;'],
  ['const eta0=min(oldEta,up(max(block(topOdd,mixOdd),evenCap)));','const etaGrid=min(oldEta,up(max(block(topOdd,mixOdd),evenCap))),eta0=physical?min(etaGrid,up(add(max(x,varV),signedOp))):etaGrid;']
 ];for(const [a,b] of edits){if(src.split(a).length!==2)throw Error('unexpected raw specialization '+a);src=src.replace(a,b);}return src;
}
module.exports={build,value,aggregate,extend};