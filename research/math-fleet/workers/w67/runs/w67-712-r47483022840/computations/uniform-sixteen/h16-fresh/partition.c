/* Partition ordinary 13-point words by the sorted list of ordinary degrees. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int cmp(const void *p,const void *q){return *(const int*)p-*(const int*)q;}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    int bins=atoi(argv[2]),selected=atoi(argv[1]);
    if(bins<=0||selected<0||selected>=bins)return 2;
    char line[300];int a[286],b[286],c[286],l=0;
    for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++){a[l]=i;b[l]=j;c[l++]=k;}
    while(fgets(line,sizeof(line),stdin)){
        if(strlen(line)!=287||line[286]!='\n')return 3;
        int degree[13]={0};
        for(int t=0;t<286;t++)if(line[t]=='1'){degree[a[t]]++;degree[b[t]]++;degree[c[t]]++;}else if(line[t]!='0')return 3;
        qsort(degree,13,sizeof(int),cmp);uint32_t h=2166136261u;
        for(int i=0;i<13;i++){h^=(uint32_t)degree[i];h*=16777619u;}
        if((int)(h%(uint32_t)bins)==selected)fputs(line,stdout);
    }
    return ferror(stdin)||ferror(stdout);
}
