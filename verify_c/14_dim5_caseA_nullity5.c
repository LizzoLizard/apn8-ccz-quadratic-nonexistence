// Case A (d1=5): for every 5D constant-rank-4 subspace S of Alt5(F2) with linear iso b -> A(b),
// rank of system { sum_{i,k} u_i(b) L_{ik} b_k = 0 : b != 0 } over 25 unknowns L; report nullity histogram.
#include <stdio.h>
#include <stdint.h>
static int pr[10][2]; static int kv[1024]; static int rk2[1024];
int main(){ int k=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pr[k][0]=i;pr[k][1]=j;k++;}
  for(int m=0;m<1024;m++){ int r[5]={0}; for(int t=0;t<10;t++) if(m>>t&1){r[pr[t][0]]|=1<<pr[t][1]; r[pr[t][1]]|=1<<pr[t][0];}
    int c=0,first=0; for(int v=1;v<32;v++){int ok=1; for(int i=0;i<5;i++) if(__builtin_parity(r[i]&v)){ok=0;break;} if(ok){c++; if(!first) first=v;}}
    kv[m]= (c==1)?first:0; rk2[m]=(c!=1); }
  long tot=0, hist[26]={0};
  for(int piv=0;piv<1024;piv++){ if(__builtin_popcount(piv)!=5) continue;
    int pc[5],np=0; for(int c=0;c<10;c++) if(piv>>c&1) pc[np++]=c;
    int fpos[50][2],nf=0; for(int i=0;i<5;i++) for(int c=pc[i]+1;c<10;c++) if(!(piv>>c&1)){fpos[nf][0]=i;fpos[nf][1]=c;nf++;}
    for(long f=0; f<(1L<<nf); f++){ int b[5]; for(int i=0;i<5;i++) b[i]=1<<pc[i];
      for(int t=0;t<nf;t++) if(f>>t&1) b[fpos[t][0]]|=1<<fpos[t][1];
      int ok=1, u[32]; for(int s=1;s<32&&ok;s++){ int x=0; for(int i=0;i<5;i++) if(s>>i&1) x^=b[i]; if(x==0||rk2[x]) ok=0; else u[s]=kv[x]; }
      if(!ok) continue; tot++;
      uint32_t pv[25]={0}; int rank=0;
      for(int s=1;s<32;s++){ uint32_t row=0; for(int i=0;i<5;i++) if(u[s]>>i&1) for(int kk=0;kk<5;kk++) if(s>>kk&1) row|=1u<<(5*i+kk);
        while(row){int bt=31-__builtin_clz(row); if(pv[bt]) row^=pv[bt]; else {pv[bt]=row; rank++; break;}} }
      hist[25-rank]++; } }
  printf("constant-rank-4 5D subspaces: %ld\n",tot); for(int n=0;n<26;n++) if(hist[n]) printf("  nullity %d: %ld\n",n,hist[n]);
}
