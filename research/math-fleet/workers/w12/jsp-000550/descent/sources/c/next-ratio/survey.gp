{
for(i=1,5,my(ab=[[1,12],[1,3],[1,4],[1,6],[2,3]][i]);fieldNext(ab[1],ab[2]);my(keep=vector(#repsNext,j,j-1));
keep=locNext(2,7,keep);if(#keep,keep=locNext(3,4,keep));if(#keep,keep=locNext(5,2,keep));
print("SURVEY ",[anext,bnext,keep]));
}
