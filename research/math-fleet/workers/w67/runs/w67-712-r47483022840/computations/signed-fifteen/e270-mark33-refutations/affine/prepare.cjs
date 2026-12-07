const modelStar=require('./star.cjs');
function prepare(d,L,eng){
 for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){const x=d.v[i],y=d.v[j];d.fullTables[i][j]=d.fullTables[i][j].filter(([ab,ba,c5,c6,h])=>{const c=13-(x.d-1)*ab-(y.d-1)*ba-x.inc[0]*y.inc[0]-c5-c6-h;return !(270-x.p-y.p+c===172&&19-x.h-y.h+h<=14);});}d.affine=true;
 
 d.star=modelStar(d,L,eng);return d;
}
module.exports=prepare;
