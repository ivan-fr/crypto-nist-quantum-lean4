OPENQASM 2.0;
include "qelib1.inc";
// circuit: keccak_chi5_inplace_w5_nct
// primitive: keccak_chi5
// n_bits: 5
// model: unitary_nct
// mapping: inplace_identity
// width: 5
// out_perm: identity
// metrics: w=5 t=0 td=0 toff=7 toff_d=7 and=0 and_dg=0 cnot=0 x=12 meas=0 fd=11 dyn_par=11 qiskit_d=11 td_x_w=35
qreg q[5];
x q[1];
x q[3];
ccx q[1],q[2],q[0];
ccx q[3],q[4],q[2];
x q[0];
x q[1];
ccx q[0],q[1],q[4];
x q[2];
x q[3];
ccx q[2],q[3],q[1];
x q[1];
x q[2];
ccx q[1],q[2],q[0];
x q[0];
x q[4];
ccx q[0],q[4],q[3];
x q[4];
ccx q[1],q[2],q[0];
x q[1];
